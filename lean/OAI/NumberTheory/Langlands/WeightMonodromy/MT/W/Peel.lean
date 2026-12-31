module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Edge
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Window
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Separate
import OAI.NumberTheory.Langlands.BTBasic

/-!
# Removing an initial temperature layer

Translating implications across all models amounts to ordinary
warming of meter states. This includes edge compatibility.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

variable {B : Bank} [Basis B]

section Loosen
variable {X Y Z : AL}

def loosen (t : ℝ) (P : Em B.geo X) :=
  floorQ ⊔ P.translate (-t)

variable {P : Em B.geo X} {Q : Em B.geo Y} {S : Em B.geo Z}
    {t : ℝ}

lemma loosen_floor : floorQ ≤ loosen t P := le_sup_left

lemma loosen_mono (t) {P Q : Em B.geo X} (le : P ≤ Q) :
    loosen t P ≤ loosen t Q :=
  sup_le_sup le_rfl ((Em.translate_le_translate _).mpr le)

lemma loosen_zero (h : floorQ ≤ P) : loosen 0 P = P := by
  rw [loosen, neg_zero, Em.translate_zero, sup_eq_right.mpr h]
private lemma tsup (P Q : Em B.geo X) (t) :
    (P ⊔ Q).translate t = P.translate t ⊔ Q.translate t :=
  shift_sup ..

lemma loosen_more (P : Em B.geo X) (s) (ht : 0 ≤ t) :
    loosen t (loosen s P) = loosen (s+t) P := by
  rw [loosen,loosen,loosen,tsup,Em.translate_translate,neg_add,← sup_assoc,floorQ,
    Em.translate_c,zero_add,sup_eq_left.mpr (Em.c_le_c B.geo X (neg_nonpos.mpr ht))]

lemma loosen_eq :
    loosen t P = (P ⊔ Em.c B.geo X t).translate (-t) := by
  rw [loosen,tsup,Em.translate_c,add_neg_cancel,sup_comm,floorQ]

lemma loosen_le (hp : floorQ ≤ P) (ht : 0 ≤ t) : loosen t P ≤ P := by
  refine sup_le hp ?_
  simpa using EmCore.translate_le P (neg_nonpos.mpr ht)

lemma loosen_c (X : AL) (t) :
    loosen t (Em.c B.geo X t) = floorQ := by rw [loosen_eq,sup_idem,Em.translate_c,add_neg_cancel,floorQ]

/-- Simultaneous loosening preserves implications between readings. -/
lemma looser (r : X → Y → Prop) (f : X → Y → Z)
    (h : ∀ (m : Model B) {x y}, m.Read P x → m.Read Q y → (∀ i, r (x i) (y i)) →
      m.Read S (fun i => f (x i) (y i)))
    {m : Model B} {x y} (hx : m.Read (loosen t P) x) (hy : m.Read (loosen t Q) y)
    (hr : ∀ i, r (x i) (y i)) :
    m.Read (loosen t S) (fun i => f (x i) (y i)) := by
  refine hx.yields₂ hy (hx.cyl.map₂ hy.cyl f) ?_
  intro s a b
  rw [loosen,floorQ,sees_drop] at *
  constructor
  · have k : Sees ((Em.c B.geo X 0).pair (Em.c B.geo Y 0)) s.x
        (fun i => (x (s.draw i), y (s.draw i))) := sees_pair_iff.mpr ⟨a.1,b.1⟩
    rw [Em.pair_c] at k
    exact Low.comp k Z ⟨fun x => f x.1 x.2,True.intro⟩
  · obtain ⟨_,low⟩ := s.low
    obtain ⟨_,_,_,g⟩ := separate (A := s.A) (fun _ u => (low _ u).warm t)
    exact (g ..).mp (h _ ((g ..).mpr a.2) ((g ..).mpr b.2) (fun _ => hr _))

lemma looser_one (f : X → Y)
    (h : ∀ (m : Model B) {x}, m.Read P x → m.Read Q (fun i => f (x i)))
    {m : Model B} {x} (hx : m.Read (loosen t P) x) :
    m.Read (loosen t Q) (fun i => f (x i)) :=
  looser (fun _ _ => True) (fun a _ => f a) (fun _ _ _ k _ _ => h _ k) hx hx (fun _ => trivial)
end Loosen

variable {p : ℕ} [Fact p.Prime] {A D : Node p} {l : ℕ} {e : Edge A D}
    {P : Plate B A l} {Q : Plate B D l} {t : ℝ}

lemma Rises.loosen (h : Rises e P Q) (ht : 0 ≤ t) :
    Rises e (loosen t P) (loosen t Q) :=
  fun _ _ _ hx hy => looser (P := P) (Q := floorQ (A := pile p l D.s)) (S := Q)
    e.SRel (fun _ b => b) h hx (hy.mono (loosen_le le_rfl ht))

lemma Rises.collar (h : Rises e P Q) (ht : 0 ≤ t) :
    Rises e (P ⊓ Em.c _ _ t) (Q ⊓ Em.c _ _ t) := by
  intro m x y hx hy rel
  obtain ⟨z,hx,hz⟩ := Model.read_inf.mp hx
  obtain ⟨f,k⟩ := e.lift l
  have hz' := hz.anchor_post (pile p l D.s) f
  exact Model.read_inf.mpr ⟨_,h m hx (hy.sub (hz'.mono (Em.c_le_c _ _ ht)))
    (fun j => (rel j).sub (k (z j))),hz'⟩

variable {H : Hub B p} {f : Fin l → Image}

lemma Sheet.loosen_lower (h : Sheet H A f P) (ht : 0 ≤ t) (i) :
    H.q A (peel t (f i)) ≤ front (loosen t P) i := by
  rw [(H.glass A).peel_window (h.fit i) ht,← h.grade i,← front_translate,
    ← front_c (p := p) 0 i]
  exact sup_le (front_mono loosen_floor i) (front_mono le_sup_right i)

lemma Sheet.loosen (h : Sheet H A f P) (ht : 0 ≤ t)
    (k : ∀ i, front (P ⊓ Em.c _ _ t) i = front P i ⊓ Em.c _ _ t) :
    Sheet H A (fun i => peel t (f i)) (loosen t P) := by
  refine ⟨fun i => (h.fit i).peel ht, loosen_floor,fun i => ?_⟩
  have a := inf_strict (P := P) (Q := Em.c _ _ t) (fun j => by rw [front_c,k]) i
  rw [(H.glass A).peel_window (h.fit i) ht,loosen_eq,front_translate,
    ← a,front_c,h.grade,← loosen_eq]
  rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
