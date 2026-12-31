module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Node
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Front
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain.Law
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Window

/-!
# Sheets

A sheet for a profile (one window per grade) is a probe above floor
zero with exactly the specified fronts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Analysis.Langlands.Square Filter

structure Hub (B : Bank) (p : ℕ) [Fact p.Prime] extends Plain.SetUp B p where
  law : Plain.BaseLaw toSetUp

variable {p : ℕ} [Fact p.Prime] {B : Bank} [Basis B] {l : ℕ}

namespace Hub

open ArithmeticGeometry.Langlands

variable (H : Hub B p)

abbrev q (A : Node p) := H.toSetUp.w A.s

omit [Basis B] in
lemma glass (A : Node p) :
    Glass B 1 (OFit .base A.s) (H.q A) := H.law.glass A.s

variable {A D : Node p} {f g : Image}

lemma rank (hf : OFit .base A.s f) : rk (H.q A f) = ∫ x, f x ∂rays := by
  rw [Em.rk_eq,(H.glass _).lon_eq hf,Nat.cast_one,one_mul]

omit [Basis B] in
lemma floor (hf : OFit .base A.s f) : floorQ ≤ H.q A f :=
  (H.glass A).nonneg hf

lemma pull_eq {h : A.n ≤ D.n} (c : D.s →+ A.s)
    (e : ∀ x, A.s.embed (c x) = Ball.reduce p h (D.s.embed x))
    (ha : OFit .base A.s f) (hd : OFit .base D.s f) :
    H.q D f = pull (H.q A f) (labOf D.s) c := by
  have u := H.law.pull h D.s A.s c 1 (fun _ => by rw [map_one,one_mul,e]) depth_one hd ha
  rw [spend,zero_mul] at u
  have z : f =ᵐ[rays] fade 0 f :=
    hd.nonneg.mono fun x hx => by simp [fade,hx]
  rw [(H.glass D).ae_window hd z]
  exact pulls_iff.mp u

lemma transfer {M : Model B} (e : Edge A D) (hf : OFit .base A.s f)
    {x : Ω → A.s} {y : Ω → D.s}
    (hx : M.Read (A := labOf A.s) floorQ x) (hy : M.Read (A := labOf D.s) floorQ y)
    (hr : ∀ j, e.Rel (x j) (y j)) :
    M.Read (H.q A f) x ↔ M.Read (H.q D f) y := by
  let C : Node p := ⟨A.n, D.s.down e.le⟩
  have hc : OFit .base C.s f := hf.mono (Sample.width_mono e.incl) le_rfl
  rw [H.pull_eq (A := C) (D := A) (h := le_rfl) (Sample.incl e.incl).toAddMonoidHom
    (fun _ => (Ball.reduce_self ..).symm) hc hf,
    H.pull_eq (A := C) (h := e.le) (D.s.reduce e.le).toAddMonoidHom (fun _ => rfl) hc (e.fit hf),
    read_pull,read_pull,and_iff_right hx,and_iff_right hy]
  exact iff_of_eq (congrArg _ (funext fun j => C.s.injective (hr j)))
end Hub

abbrev Plate (B : Bank) (A : Node p) (l : ℕ) :=
  Probe B (Stack p l A.s)

structure Sheet (H : Hub B p) (A : Node p) (f : Fin l → Image) (P : Plate B A l) : Prop where
  fit (i) : OFit .base A.s (f i)
  floor : floorQ ≤ P
  grade (i) : front P i = H.q A (f i)

namespace Sheet

variable {H : Hub B p} {A D : Node p} {f g : Fin l → Image}
  {P Q : Plate B A l} (h : Sheet H A f P)
include h

lemma rank : rk P = ∑ i, ∫ x, f i x ∂rays := by
  rw [← sum_front]
  exact Finset.sum_congr rfl fun i _ => by rw [h.grade,H.rank (h.fit i)]

lemma congr (he : ∀ i, f i =ᵐ[rays] g i) : Sheet H A g P :=
  ⟨fun i => (h.fit i).congr (he i), h.floor, fun i => (h.grade i).trans
    ((H.glass _).ae_window (h.fit i) (he i))⟩

lemma eq (k : Sheet H A f Q) (e : P ≤ Q) : P = Q :=
  em_eq_of_rk e (k.rank.trans h.rank.symm).le

lemma pull_stable (h' : A.n ≤ D.n) (c : D.s →+* A.s)
    (hc : ∀ x, A.s.embed (c x) = Ball.reduce p h' (D.s.embed x))
    (hd : ∀ i, OFit .base D.s (f i)) :
    Sheet H D f (pull P (pile p l D.s) (Stack.map p l c).toAddMonoidHom) := by
  refine ⟨hd,pull_ge ..,fun i => Eq.symm (grades_eq (f := fun j => H.q D (f j))
    (g := front _) ?_ ?_ i)⟩
  · intro j
    rw [H.pull_eq c.toAddMonoidHom hc (h.fit j) (hd j),← h.grade]
    exact front_pull _ _ (fun _ => _) (fun _ _ _ k => k.map c) j
  · rw [sum_front]
    apply (rk_pull h.floor ..).trans
    simp [h.rank,H.rank (hd _)]
end Sheet

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
