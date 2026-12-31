module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Sheet

/-!
# Descent across an edge

`Rises` says that readings at low precision translate to readings
for *any* lift to the high alphabet (at floor 0). Given sheets of
the same profile it also implies the reverse transfer.

Suppose the high probe Q is blind to the ambiguity of lifting.
Then push Q down to low precision along the reduction
map D → C, then pull along the inclusion A → C. We get the sheet
of the same profile on the low node A. Here:

* For D → C, use that readings *equal* the preimage (inside the
  floor) of the low-precision readings. This equality passes to
  leading coefficients.
* For A → C use `Sheet.pull_stable`: grades bounded below and
  rank bounded above.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

variable {p : ℕ} [Fact p.Prime] {B : Bank} {l : ℕ} {A D : Node p}

abbrev Safe (M : Model B) (A : Node p) {l} (x : Ω → Stack p l A.s) :=
  M.Read (A := pile p l A.s) floorQ x

def Rises (e : Edge A D) (P : Plate B A l) (Q : Plate B D l) : Prop :=
  ∀ (M : Model B) {x y}, M.Read P x → Safe M D y →
    (∀ j, e.SRel (x j) (y j)) → M.Read Q y

def Falls (e : Edge A D) (P : Plate B A l) (Q : Plate B D l) : Prop :=
  ∀ (M : Model B) {x y}, Safe M A x → M.Read Q y →
    (∀ j, e.SRel (x j) (y j)) → M.Read P x

def Kills (e : Edge A D) (Q : Plate B D l) : Prop :=
  ∀ (M : Model B) {y}, Safe M D y →
    (∀ j, e.SRel 0 (y j)) → M.Read Q y

variable [Basis B] {H : Hub B p} {f : Fin l → Image} {e : Edge A D}
    {P : Plate B A l} {Q : Plate B D l}

lemma Safe.lift {M : Model B} {x : Ω → Stack p l A.s} (hx : Safe M A x) (e : Edge A D) :
    ∃ y, Safe M D y ∧ ∀ j, e.SRel (x j) (y j) := by
  obtain ⟨g,h⟩ := e.lift l
  exact ⟨_,hx.anchor_post _ g,fun _ => h _⟩

lemma Rises.kills (h : Rises e P Q) : Kills e Q :=
  fun M _ => h M (M.read_const P 0)

lemma Rises.reflect {P' : Plate B A l} {Q' : Plate B D l}
    (h : Rises e P Q) (k : Falls e P' Q') (hp : floorQ ≤ P) (le : Q' ≤ Q) :
    P' ≤ P := by
  apply le_by
  intro M x hx
  obtain ⟨_,hy,t⟩ := Safe.lift (hx.mono hp) e
  exact k M (hx.mono hp) ((h M hx hy t).mono le) t

lemma Rises.lower (h : Rises e P Q) (hp : floorQ ≤ P)
    (i) {f} (ha : OFit .base A.s f) (hq : H.q D f ≤ front Q i) :
    H.q A f ≤ front P i := by
  apply le_by
  intro M a k
  obtain ⟨x,k,hx⟩ := read_front.mp k
  obtain ⟨g,h0,t⟩ := e.lift0
  let up (x : Stack p l A.s) := Stack.mk p (g ∘ x.coeff)
  have u x j : (up x).coeff j = g (x.coeff j) := Stack.coeff_mk ..
  have s : M.Read (front floorQ i : Probe B A.s) a :=
    read_front.mpr ⟨_,k.mono hp,hx⟩
  rw [floorQ,front_c] at s
  apply (H.transfer e ha s (s.anchor_post _ g) (fun _ => t _)).mpr
  have ky := h M k ((k.mono hp).anchor_post _ up)
    (fun j z => by rw [u]; apply t)
  exact (read_front.mpr ⟨_,ky,fun j =>
    (hx j).transport (fun _ => g) (fun _ => h0) (u _)⟩).mono hq

private lemma vertical (k : Kills e Q) (hq : Sheet H D f Q)
    (hf : ∀ i, OFit .base A.s (f i)) (g : D.s →+* A.s)
    (hg : ∀ x, e.Rel (g x) x) :
    ∃ P, Sheet H A f P ∧ Rises e P Q ∧ Falls e P Q := by
  let r := Stack.map p l g
  have t x y : e.SRel x y ↔ r y = x := by
    rw [Stack.ext_iff]
    simp only [r,Stack.coeff_map]
    exact forall_congr' fun _ => ⟨fun h => A.s.injective (Eq.trans (hg _) h.symm),
      fun h => h ▸ hg _⟩
  have hr : Function.Surjective r :=
    let ⟨_,h⟩ := e.lift l
    fun x => ⟨_, (t ..).mp (h x)⟩
  obtain ⟨P,h⟩ := push_down Q (pile p l A.s) r.toAddMonoidHom hr
  have hp : floorQ ≤ P := by
    apply le_by
    rintro M _ a
    obtain ⟨_,b,rfl⟩ := (h ..).mp a
    exact (b.mono hq.floor).anchor_post (pile p l A.s) r
  have rises : Rises e P Q := by
    rintro M x y hx hy ht
    obtain ⟨z,hz,rfl⟩ := (h ..).mp hx
    have rel j : e.SRel 0 (y j - z j) := by
      rw [t,map_sub]
      exact sub_eq_zero.mpr ((t ..).mp (ht j))
    have a := (k M (hy.sub (hz.mono hq.floor)) rel).add hz
    simpa only [sub_add_cancel] using a
  refine ⟨P,⟨hf,hp,fun i => le_antisymm ?_ (rises.lower hp i (hf i) (hq.grade i).ge)⟩,
    rises,fun M _ _ _ b ht => (h ..).mpr ⟨_,b,funext fun j => ((t ..).mp (ht j)).symm⟩⟩
  apply le_by
  intro M a ha
  obtain ⟨up,-,he⟩ := e.lift0
  have s := ha.mono (H.floor (hf i))
  have b := (H.transfer e (hf i) s (s.anchor_post _ up) (fun _ => he _)).mp ha
  rw [← hq.grade i] at b
  obtain ⟨y,hy,lead⟩ := read_front.mp b
  refine read_front.mpr ⟨_,(h ..).mpr ⟨_,hy,rfl⟩,fun j => ?_⟩
  have u := (lead j).map g
  rw [show g (up (a j)) = a j from A.s.injective (Eq.trans (hg _) (he _).symm)] at u
  exact u

lemma Kills.descend (k : Kills e Q) (hq : Sheet H D f Q)
    (hf : ∀ i, OFit .base A.s (f i)) :
    ∃ P, Sheet H A f P ∧ Rises e P Q ∧ Falls e P Q := by
  let C := Node.mk A.n (D.s.down e.le)
  have g : Edge C D := ⟨e.le,le_rfl⟩
  let r : A.s →+* C.s := Sample.incl e.incl
  let s := Stack.map p l r
  have t x y : e.SRel x y ↔ g.SRel (s x) y := by
    simp only [s,Edge.SRel,Stack.coeff_map]
    rfl
  have kg : Kills g Q := fun M _ hy h => k M hy fun j => by rw [t,map_zero]; exact h j
  obtain ⟨_,hs,u,d⟩ := vertical kg hq
    (fun i => (hf i).mono (Sample.width_mono e.incl) le_rfl) (D.s.reduce _) (fun _ => rfl)
  exact ⟨_,hs.pull_stable (D := A) le_rfl r (fun _ => (Ball.reduce_self ..).symm) hf,
    fun M _ _ hx hy h => u M (read_pull.mp hx).2 hy (fun j => (t ..).mp (h j)),
    fun M _ _ hx hy h => read_pull.mpr ⟨hx,d M
      (hx.anchor_post (pile p l C.s) s) hy (fun j => (t ..).mp (h j))⟩⟩

lemma Rises.falls (h : Rises e P Q) (hp : Sheet H A f P) (hq : Sheet H D f Q) :
    Falls e P Q := by
  obtain ⟨_,hk,-,d⟩ := h.kills.descend hq hp.fit
  rw [← hk.eq hp (h.reflect d hp.floor le_rfl)]
  exact d

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
