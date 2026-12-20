module
public import OAI.NumberTheory.RankCircuits.Crystal.Iris

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.NF
open NSA

open Growth
variable {k : NF} {I J L : Obj.{0}}

/-- Local entry bound. -/
@[internal] def Iris.Capped (i : k.Iris) (t : ℝˢ) (A : k.mat I J) :=
  ∀ x y, i.abs (A x y) ≤ t

namespace Iris
variable {i : k.Iris} {t : ℝˢ} {A B : k.mat I J}

lemma Capped.zero (h : 0 ≤ t) : i.Capped t (0 : k.mat I J) := by
  standardize with h; simp [h]

lemma Capped.add (h : i.Capped t A) (g : i.Capped t B) : i.Capped t (A+B) := by
  standardize with h g
  intro x y; rw [Matrix.add_apply,map_add]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h x y) (g x y))

lemma Capped.mul [fj : HFinite J] {u : ℝˢ} {C : k.mat J L}
    (h : i.Capped t A) (g : i.Capped u C) (nonneg : 0 ≤ t) (nonneg' : 0 ≤ u) :
    i.Capped (t*u) (A*C) := by
  standardize with fj h g nonneg nonneg'
  let := Fintype.ofFinite J
  intro x y; rw [Matrix.mul_apply,map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro j _; rw [map_mul,norm_mul]
  exact mul_le_mul (h x j) (g j y) (norm_nonneg _) nonneg


lemma Capped.mul₁ [HFinite J] {C : k.mat J L} (h : i.Capped 1 A) (g : i.Capped 1 C) :
    i.Capped 1 (A*C) := (mul_one (1:ℝˢ)) ▸ h.mul g (by simp) (by simp)

lemma Capped.one : i.Capped 1 (1 : k.mat I I) := by
  classical
  standardize; intro x y
  rw [Matrix.one_apply]; split <;> simp

end Iris

variable [fi : HFinite I]
open Classical

instance instInvMat : Inv (k.mat I I) :=
  ⟨fun A => ★(letI := fi; letI := Fintype.ofFinite I; A⁻¹)⟩

variable {A B : k.mat I I}

lemma Full.inv_mul (h : Full A) : A⁻¹ * A = 1 := by
  standardize with fi h
  let := Fintype.ofFinite I
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp h))

lemma Full.mul_inv (h : Full A) : A * A⁻¹ = 1 := by
  have g := h.inv_mul
  standardize with fi g; let := Fintype.ofFinite I
  exact mul_eq_one_comm.mp g

lemma linv_full (h : B*A = 1) : Full A ∧ A⁻¹ = B := by
  standardize with fi h
  let := Fintype.ofFinite I
  exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr
    ⟨⟨A,B,mul_eq_one_comm.mp h,h⟩,rfl⟩, Matrix.inv_eq_left_inv h⟩

lemma Full.inv_facts (h : Full A) : Full A⁻¹ ∧ A⁻¹⁻¹ = A := linv_full h.mul_inv

lemma Full.prod_facts (h : Full A) (g : Full B) : Full (A*B) ∧ (A*B)⁻¹ = B⁻¹ * A⁻¹ := by
  have ha := h.inv_mul
  have hb := g.inv_mul
  apply linv_full
  standardize with fi ha hb; let := Fintype.ofFinite I
  rw [mul_assoc, ←mul_assoc _ A, ha, one_mul, hb]

/-- Isometry at the given place. -/
@[internal] def Iris.Neutral (i : k.Iris) (A : k.mat I I) :=
  Full A ∧ i.Capped 1 A ∧ i.Capped 1 A⁻¹

namespace Iris
variable {i : k.Iris}

lemma Neutral.linv (h : B*A = 1) (g : i.Capped 1 A) (f : i.Capped 1 B) :
    i.Neutral A := ⟨(linv_full h).1,g,(linv_full h).2.symm ▸ f⟩

lemma Neutral.one : i.Neutral (1 : k.mat I I) := by
  refine Neutral.linv ?_ .one .one
  standardize with fi; let := Fintype.ofFinite I; exact one_mul _

lemma Neutral.inv (h : i.Neutral A) : i.Neutral A⁻¹ :=
  .linv h.1.mul_inv h.2.2 h.2.1

lemma Neutral.mul (h : i.Neutral A) (g : i.Neutral B) : i.Neutral (A*B) :=
  ⟨(h.1.prod_facts g.1).1,h.2.1.mul₁ g.2.1,
    (h.1.prod_facts g.1).2.symm ▸ g.2.2.mul₁ h.2.2⟩

end Iris

/-- Local isometry over p (all places). -/
@[internal] def UnitAt (k : NF) (p : HPri) (A : k.mat I I) :=
  Full A ∧ k.IntegralAt p A ∧ k.IntegralAt p A⁻¹

omit fi in
lemma IntegralAt.capped {i : k.Iris} (h : k.IntegralAt i.p A) : i.Capped 1 A := by
  standardize with h; exact h i.emb

lemma UnitAt.neutral {i : k.Iris} (h : k.UnitAt i.p A) : i.Neutral A :=
  ⟨h.1,h.2.1.capped,h.2.2.capped⟩

variable {p : HPri}

lemma UnitAt.linv (h : B*A = 1) (g : k.IntegralAt p A) (f : k.IntegralAt p B) :
    k.UnitAt p A := ⟨(linv_full h).1,g,(linv_full h).2.symm ▸ f⟩

lemma UnitAt.inv (h : k.UnitAt p A) : k.UnitAt p A⁻¹ :=
  .linv h.1.mul_inv h.2.2 h.2.1

end OAI.NumberTheory.RankCircuits.Square.NF
