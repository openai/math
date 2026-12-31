module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Harvest
public import OAI.NumberTheory.Langlands.AG.Ideal

/-!
# Separating two fees via pointwise minimum
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Crewed

variable {R : Roster} {S : Shape R} {O P : Layer S}

namespace Crewed

open VDivR
variable [ClimateAPI S] {M : Farm O} {N : Farm P} {g : M.Transplant N}

lemma parts_min (n : N.Climate) (ok : g.OK)
    {d e} (hd : Eff d) (he : Eff e) {c} (hc : Eff c)
    (h : ∀ y : N.param.Touch, y.eval c = min (y.eval (g.fee d)) (y.eval (g.fee e))) :
    g.Parts d e := by
  obtain ⟨D⟩ := n.rows
  have dl : Eff (g.fee d-c) := by
    apply D.eff (((ok.eff hd).rational).sub hc.rational)
    intro i
    unfold Parameter.Rows.val
    rw [map_sub, h]
    exact sub_nonneg.mpr (min_le_left ..)
  have er : Eff (g.fee e-c) := by
    apply D.eff (((ok.eff he).rational).sub hc.rational)
    intro i
    unfold Parameter.Rows.val
    rw [map_sub, h]
    exact sub_nonneg.mpr (min_le_right ..)
  refine ⟨_, _, _, hc, dl, er, by abel, by abel, Set.disjoint_left.mpr ?_⟩
  intro x hl hr
  obtain ⟨y, e⟩ := n.center x
  have h₁ := (y.center_mem n.good.toRegular dl).mp (e.symm ▸ hl)
  have h₂ := (y.center_mem n.good.toRegular er).mp (e.symm ▸ hr)
  rw [map_sub, sub_pos] at h₁ h₂
  exact (lt_min h₁ h₂).ne (h y)

/-- Enough to refine for integral minima. -/
lemma split_integer {B : Bunker S} (hv : B.Harvest) (i : B.I)
    (step : ∀ D E : VDiv (B.M i).param, D.Effective → E.Effective →
      ∃ j, ∃ g ∈ B.moves i j, g.OK ∧
      ∃ C : VDiv (B.M j).param, C.Effective ∧ ∀ y : (B.M j).param.Touch,
        y.val C = min (y.eval (g.fee (RealCoeff.of D))) (y.eval (g.fee (RealCoeff.of E))))
    {d e} (hd : Eff d) (he : Eff e) :
    ∃ j, ∃ g ∈ B.moves i j, g.Parts d e := by
  obtain ⟨n, hn, D, hD, fD⟩ := hd
  obtain ⟨m, hm, E, hE, fE⟩ := he
  obtain ⟨j, g, hg, ok, C, hC, h⟩ := step _ _ (hD.nsmul m) (hE.nsmul n)
  refine ⟨j, g, hg, parts_min (hv.climate j) ok
    ⟨n, hn, D, hD, fD⟩ ⟨m, hm, E, hE, fE⟩
    ((eff_of hC).smul (q := (m*n : ℚ)⁻¹) (by positivity)) ?_⟩
  intro y
  rw [map_rat_smul, Parameter.Touch.eval_of, h, map_nsmul, map_nsmul RealCoeff.of, ← fD, ← fE,
    smul_comm n m, ← mul_smul, ← mul_smul]
  simp only [map_nsmul, nsmul_eq_mul, Rat.smul_def, Rat.cast_inv, Rat.cast_mul,
    Rat.cast_natCast, Nat.cast_mul]
  rw [← mul_min_of_nonneg _ _ (by positivity), inv_mul_cancel_left₀ (by positivity)]

section
variable {k : Type} [CommRing k] (A : ValEnv k)

lemma vIdeal_anti {I J : Ideal A.R} (i : I.FG) (hi : I ≠ ⊥)
    (h : I ≤ J) :
    A.vIdeal J ≤ A.vIdeal I := by
  obtain ⟨x, hx, rfl⟩ := A.exists_gen i hi
  rw [A.vIdeal_span hx]
  exact A.vIdeal_le (h (Ideal.subset_span rfl)) hx

lemma vIdeal_min {I J : Ideal A.R} (i : I.FG) (hi : I ≠ ⊥)
    (j : J.FG) (hj : J ≠ ⊥) :
    A.vIdeal (I ⊔ J) = min (A.vIdeal I) (A.vIdeal J) := by
  rcases total_of (· ≤ ·) I J with h | h
  · rw [sup_of_le_right h, min_eq_right (vIdeal_anti A i hi h)]
  · rw [sup_of_le_left h, min_eq_left (vIdeal_anti A j hj h)]

variable {X : Space k} {G : GD X} {t : Parameter G} {I J : QIdeal X}

lemma ofIdeal_min (i : I.FG) (hi : I.vanishing ⊆ t.sec.zeroSet)
    (j : J.FG) (hj : J.vanishing ⊆ t.sec.zeroSet) (x) :
    VHeight.ofIdeal t (I ⊔ J) A x = min (VHeight.ofIdeal t I A x) (VHeight.ofIdeal t J A x) := by
  unfold VHeight.ofIdeal
  rw [QIdeal.val_sup]
  exact vIdeal_min _ (i _) (VHeight.ofIdeal_ne hi _ _ x.2)
    (j _) (VHeight.ofIdeal_ne hj _ _ x.2)

end

omit [ClimateAPI S] in
lemma fee_min (f : N.Map M)
    {I J : QIdeal M.space} {C D E}
    (i : I.FG) (hi : I.vanishing ⊆ M.param.sec.zeroSet)
    (j : J.FG) (hj : J.vanishing ⊆ M.param.sec.zeroSet)
    (hc : VHeight.ofIdeal N.param ((I ⊔ J).pull f.map) = VHeight.ofDiv _ C)
    (hd : VHeight.ofIdeal M.param I = VHeight.ofDiv _ D)
    (he : VHeight.ofIdeal M.param J = VHeight.ofDiv _ E)
    (y : N.param.Touch) :
    y.val C = min (y.eval (f.transplant.fee (RealCoeff.of D)))
      (y.eval (f.transplant.fee (RealCoeff.of E))) := by
  have eq : f.transplant.fee = VDivR.pull f.gdMap f.away := rfl
  rw [eq, pull_of, pull_of, y.eval_of, y.eval_of]
  have eq' (V) : y.val V = VHeight.ofDiv N.param V y.A ⟨y.x, y.hx⟩ := rfl
  rw [eq', eq', eq', ← hc, VHeight.ofDiv_pull, VHeight.ofDiv_pull,
    VHeight.ofIdeal_pull f.away, ← hd, ← he]
  exact ofIdeal_min _ i hi j hj _

end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
