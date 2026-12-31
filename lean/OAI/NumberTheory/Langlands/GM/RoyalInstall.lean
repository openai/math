module

public import OAI.NumberTheory.Langlands.GM.RoyalBasic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.NoncommRing

/-!
# Installing Royal by minimizing centralizer dimension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM

open _root_.Matrix
open scoped Kronecker
variable {ι J J' : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Fintype J'] [DecidableEq J']
local notation "A" => Matrix ι ι ℂ
local notation "B" => Matrix J J ℂ


private def bracket (T : A) : A →ₗ[ℂ] A where
  toFun X := T * X - X * T
  map_add' X Y := by noncomm_ring
  map_smul' c X := by simp [smul_sub]

private lemma bracket_eq (T X : A) : bracket T X = T * X - X * T := rfl

private lemma diagonalize {T : A} (h : T.IsHermitian) :
    ∃ g : Aˣ, g.valᴴ = g⁻¹.val ∧ ∃ d, adG g T = diagonal d := by
  refine ⟨Unitary.toUnits (star h.eigenvectorUnitary), rfl, RCLike.ofReal ∘ h.eigenvalues, ?_⟩
  exact h.conjStarAlgAut_star_eigenvectorUnitary


private lemma bracket_retract {T : A} (h : T.IsHermitian) :
    ∃ D : Module.End ℂ A, ∀ X, D (bracket T (bracket T X)) = bracket T X := by
  obtain ⟨g,_,d,hd⟩ := diagonalize h
  let D : Module.End ℂ A :=
    { toFun := fun X => of fun i j => X i j / (d i - d j)
      map_add' := by intros; ext; simp [add_div]
      map_smul' := by intros; ext; simp [mul_div_assoc] }
  refine ⟨(adG g).symm.toLinearMap ∘ₗ D ∘ₗ (adG g).toLinearMap, ?_⟩
  intro X
  apply (adG g).injective
  change (adG g) ((adG g).symm (D (adG g _))) = _
  simp only [AlgEquiv.apply_symm_apply, bracket_eq, map_sub, map_mul, hd]
  ext i j
  simp only [D, LinearMap.coe_mk, AddHom.coe_mk, of_apply,
    Matrix.sub_apply, diagonal_mul, mul_diagonal]
  simp only [← sub_div]
  by_cases he : d i = d j
  · rw [he, sub_self, div_zero]; ring
  · rw [div_eq_iff (sub_ne_zero.mpr he)]; ring

/-- A generic linear combination shrinks the centralizer. -/
private lemma shrink {T S : A} (h : T.IsHermitian) (hs : Commute T S) :
    ∃ t : ℝ, LinearMap.ker (bracket (S - (t : ℂ) • T)) ≤
      LinearMap.ker (bracket T) ⊓ LinearMap.ker (bracket S) := by
  obtain ⟨D,hD⟩ := bracket_retract h
  let F : Module.End ℂ A := D ∘ₗ bracket S
  obtain ⟨t,ht⟩ := (F.finite_hasEigenvalue.preimage Complex.ofReal_injective.injOn).exists_notMem
  refine ⟨t, ?_⟩
  intro X hX
  have e : bracket S X = (t : ℂ) • bracket T X := by
    rw [LinearMap.mem_ker, bracket_eq, sub_mul, mul_sub,
      smul_mul_assoc, mul_smul_comm] at hX
    rw [bracket_eq,bracket_eq,smul_sub,← sub_eq_zero]
    exact (by abel : _ = (S * X - (t : ℂ) • (T * X)) -
      (X * S - (t : ℂ) • (X * T))).trans hX
  have ee : F (bracket T X) = (t : ℂ) • bracket T X := by
    have hc : bracket S (bracket T X) = bracket T (bracket S X) := by
      simp only [bracket_eq, sub_mul,mul_sub]
      rw [← mul_assoc S T, ← mul_assoc T S, mul_assoc X T, mul_assoc X S, hs.eq]
      noncomm_ring
    change D _ = _
    rw [hc,e,map_smul,map_smul,hD]
  have hz : bracket T X = 0 := by
    by_contra hn
    apply ht
    refine Module.End.hasEigenvalue_iff.mpr ?_
    intro hbot
    have hm := Module.End.mem_eigenspace_iff.mpr ee
    rw [hbot] at hm
    exact hn hm
  rw [hz,smul_zero] at e
  exact ⟨hz,e⟩

private lemma mem_bracket {T X : A} :
    X ∈ LinearMap.ker (bracket T) ↔ Commute T X :=
  LinearMap.mem_ker.trans sub_eq_zero

private lemma optimal {G : Subgroup (Aˣ)} (h : HasCut G)
    (hs : ∀ g ∈ G, star g ∈ G) :
    ∃ T, Tangent G T ∧ T.IsHermitian ∧
      ∀ X, Tangent G X → Commute T X → ∀ D, Commute T D → Commute X D := by
  classical
  let p (n : ℕ) := ∃ T, Tangent G T ∧ T.IsHermitian ∧
    Module.finrank ℂ (LinearMap.ker (bracket T)) = n
  have hex : ∃ n, p n := ⟨_, 0, tangent_zero G, isHermitian_zero, rfl⟩
  obtain ⟨T,hT,ht,e⟩ := Nat.find_spec hex
  refine ⟨T,hT,ht,?_⟩
  intro X hX hc D hd
  have main (S : A) (hS : Tangent G S) (he : S.IsHermitian) (hh : Commute T S) :
      Commute S D := by
    obtain ⟨t,hk⟩ := shrink ht hh
    have le : Module.finrank ℂ (LinearMap.ker (bracket T)) ≤
        Module.finrank ℂ (LinearMap.ker (bracket (S - (t : ℂ) • T))) := by
      rw [e]
      refine Nat.find_min' hex ⟨_, ?_, ?_, rfl⟩
      · rw [sub_eq_add_neg]
        exact h.add hS (hT.smul _).neg
      · exact he.sub (ht.smul (by simp [IsSelfAdjoint]))
    rw [Submodule.eq_of_le_of_finrank_le (hk.trans inf_le_left) le] at hk
    exact mem_bracket.mp (hk (mem_bracket.mpr hd)).2
  have hc' : Commute T Xᴴ := by
    show _ * _ = _
    rw [← ht.eq, ← conjTranspose_mul, ← conjTranspose_mul, hc.eq]
  have hX' := hX.adjoint hs
  have ha := main (X + Xᴴ) (h.add hX hX') (by simp [IsHermitian, add_comm])
    (hc.add_right hc')
  have hb := main (Complex.I • (X + -Xᴴ)) ((h.add hX hX'.neg).smul _)
    (by simp [IsHermitian, smul_add]; abel) ((hc.add_right hc'.neg_right).smul_right _)
  have hb' : Commute (X + -Xᴴ) D := by
    simpa only [inv_smul_smul₀ Complex.I_ne_zero] using hb.smul_left Complex.I⁻¹
  have e' : X + Xᴴ + (X + -Xᴴ) = (2 : ℂ) • X := by rw [two_smul ℂ]; abel
  have hg := ha.add_left hb'
  rw [e'] at hg
  simpa using hg.smul_left (2 : ℂ)⁻¹

theorem HasCut.install {G : Subgroup (Aˣ)} (h : HasCut G)
    (hs : ∀ g ∈ G, star g ∈ G) :
    ∃ g : Aˣ, g.valᴴ = g⁻¹.val ∧ Royal (changeGrp G g) := by
  obtain ⟨T,hT,ht,hm⟩ := optimal h hs
  obtain ⟨g,hg,d,hd⟩ := diagonalize ht
  refine ⟨g,hg,?_⟩
  intro X hX hc
  have pull {Y} (hy : Commute (diagonal d) Y) : Commute T ((adG g).symm Y) := by
    rw [← hd] at hy
    simpa using hy.map (adG g).symm
  have hc' : Commute (diagonal d) X :=
    hc _ (hd ▸ hT.change g) (isDiag_diagonal _)
  have he (d' : ι → ℂ) : Commute X (diagonal d') := by
    have hz : Commute (diagonal d) (diagonal d') := by
      simp [Commute,SemiconjBy,mul_comm]
    simpa using (hm _ hX.of_change (pull hc') _ (pull hz)).map (adG g)
  intro i j hij
  simpa [hij] using congrArg (fun Z => Z i j) (he (Pi.single j 1)).eq
