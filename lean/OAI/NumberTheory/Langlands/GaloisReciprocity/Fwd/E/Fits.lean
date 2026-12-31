module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Company

/-! Size bounds for simultaneous plateau and grading-bin selections. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

open Cardinal

def Fits (A : Type) := #A ≤ 𝔠

namespace Fits

open Probability.Langlands

variable {A B : Type}

lemma real : Fits ℝ := mk_real.le

lemma count [Countable A] : Fits A :=
  mk_le_aleph0.trans aleph0_lt_continuum.le

lemma inj (hb : Fits B) (g : A → B) (hg : Function.Injective g) : Fits A :=
  (mk_le_of_injective hg).trans hb

lemma emb (h : Fits A) : Nonempty (A ↪ ℝ) :=
  show #A ≤ #ℝ from mk_real.symm ▸ h

lemma prod (ha : Fits A) (hb : Fits B) : Fits (A × B) := by
  rw [Fits,mk_prod,lift_id,lift_id]
  exact mul_le_of_le aleph0_lt_continuum.le ha hb

lemma sub (ha : Fits A) {p : A → Prop} : Fits (Subtype p) :=
  (mk_subtype_le p).trans ha

lemma sigma {C : A → Type} (ha : Fits A) (hc : ∀ a, Fits (C a)) : Fits (Sigma C) := by
  let e := fun i => (hc i).emb.some
  apply (ha.prod real).inj (fun x => (x.1, e x.1 x.2))
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change (i,e i x) = (j,e j y) at h
  obtain ⟨rfl,h'⟩ := Prod.mk.inj h
  rw [(e i).injective h']

lemma arrow [Countable A] (hb : Fits B) : Fits (A → B) := by
  rw [Fits,mk_arrow,lift_id,lift_id]
  exact (power_le_power_right hb).trans
    ((power_le_power_left continuum_ne_zero mk_le_aleph0).trans continuum_power_aleph0.le)

lemma complex : Fits ℂ :=
  (real.prod real).inj _ Complex.equivRealProd.injective

lemma point [Countable A] : Fits (Cov.Point A) := by
  have h : Fits (Matrix A A ℂ) := complex.arrow.arrow
  apply h.inj Cov.Point.val
  rintro ⟨x,_⟩ ⟨y,_⟩ (_ : x = y)
  congr

lemma window : Fits Window := by
  apply (count.prod (real.prod real)).inj (fun w => (w.p,w.a,w.b))
  rintro ⟨⟩ ⟨⟩
  simp

lemma band {L} : Fits (_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand L) := by
  apply (real.prod real).inj (fun w => (w.lo,w.hi))
  rintro ⟨⟩ ⟨⟩
  simp

lemma box {L} : Fits (_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Box L) := by
  apply (band.prod real).inj (fun w => (w.band,w.age))
  rintro ⟨⟩ ⟨⟩
  simp

end Fits

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
