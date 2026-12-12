module

public import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Galois
public import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Moment

/-!
# Arithmetic action on moments

The integral projection intertwines the transports with a single
affine action on moment variables. Calculation by pro-loops,
density, and Turns.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Holonomy

open Curves Matrix MatrixApprox PolyAction Kummer

variable {p : Pole} {ι : Type} {n d : ℕ}
variable {σ : Gal(ℂ/ℚ)} {u v u' v' : Dot p}

/-- Two-adic winding. -/
def wind₂ (p : Pole) (a : ProPath p.one p.one) : ℤ_[2] :=
  proBet p 1 a [false]

theorem continuous_wind₂ : Continuous (wind₂ p) :=
  (Series.continuous_get _).comp p.basis.continuous_proBetti

theorem wind₂_of (g : Loop p) : wind₂ p (.of g) = (wind g : ℤ_[2]) := by
  rw [wind₂, proBet_of, bet_single _ le_rfl]

theorem proBet_short (h : 1 ≤ n) (a) :
    (proBet p n a).coeff (short h) = wind₂ p a := by
  symm
  have le : Bound.fin 1 ≤ .fin n := by simpa
  rw [wind₂, proBet, ← p.basis.trunc_proBetti le, Series.trunc_apply _ _ (by simp)]
  rw [Series.coeff_eq]; rfl

theorem turns_amid (u v : Dot p) (a) :
    Turns (p.delta false) (amid u v a) (v.log - u.log) (wind₂ p a) := by
  have hu (d : Dot p) : Turns (p.delta false) (.of d.path) d.log 0 :=
    p.turns_path d.path false
  have ha : Turns (p.delta false) a 0 (wind₂ p a) := p.standard a false
  simpa [amid, sub_eq_neg_add] using (hu u).symm.trans (ha.trans (hu v))

theorem wind₂_gal {a a'} (h : (amid u v a).GalRel σ (amid u' v' a')) :
    wind₂ p a' = (χ σ).val * wind₂ p a + shift σ (v.log - u.log) (v'.log - u'.log) :=
  (turns_amid _ _ _).galois (turns_amid _ _ _) h

/-- First column, simple row. -/
theorem gal1_short_empty [ProGalois] (hu : Dot.Rel σ u u') (hv : Dot.Rel σ v v')
    (hn : 1 ≤ n) :
    (gal1 n σ u v u' v').val (short hn) emptyW =
      shift σ (v.log - u.log) (v'.log - u'.log) := by
  obtain ⟨a',h⟩ := exists_gal_amid hu hv (.of (1 : Loop p))
  have e := congrFun (gal1_proBet n h) (short hn)
  rw [proBet_of, map_one, one_coeff, mulVec_single_one, proBet_short, wind₂_gal h,
    wind₂_of, wind_one, Int.cast_zero, mul_zero, zero_add] at e
  exact e

variable [Fintype ι]

def profiniteTensor (p : Pole) (n : ℕ) (a : ι → ProPath p.one p.one) : Ix n ι → ℤ_[2] :=
  piKVec (fun i => (proBet p n (a i)).coeff)

theorem continuous_profiniteTensor : Continuous (profiniteTensor p (ι := ι) n) := by
  apply continuous_pi; intro w
  simp only [profiniteTensor, piKVec_apply]
  apply continuous_finsetProd; intro i _
  exact (continuous_apply _).comp (Series.continuous_coeff.comp
    (p.basis.continuous_proBetti.comp (continuous_apply i)))

theorem profiniteTensor_of (g : ι → Loop p) :
    profiniteTensor p n (fun i => .of (g i)) = bettiTensor ℤ_[2] n g := by
  simp only [profiniteTensor, bettiTensor, proBet_of]

variable [DecidableEq ι]

theorem bettiMoment_profiniteTensor (h : d ≤ n) (a : ι → ProPath p.one p.one) :
    (bettiMoment ι h).map (Int.castRingHom ℤ_[2]) *ᵥ profiniteTensor p n a =
      evalVec d (fun i => wind₂ p (a i)) := by
  have dr : DenseRange (fun g : ι → Loop p => fun i => ProPath.of (g i)) :=
    DenseRange.piMap fun _ => ProPath.denseRange_of
  induction a using dr.induction_on
  · apply isClosed_eq (continuous_const.matrix_mulVec continuous_profiniteTensor)
    apply continuous_pi; intro m
    simp only [evalVec_eq, monoEval_prod]
    apply continuous_finsetProd; intro i _
    apply Continuous.pow
    exact continuous_wind₂.comp (continuous_apply i)
  · rw [profiniteTensor_of, bettiMoment_bettiTensor]
    simp only [wind₂_of]

/-- Integral moments intertwined by Kummer affine transport. -/
theorem bettiMoment_gal [ProGalois] {s s' : Site p ι}
    (hs : Site.Rel σ s s') (h : d ≤ n) :
    (bettiMoment ι h).map (Int.castRingHom ℤ_[2]) * (gal n σ s s').val =
      affMat d ((χ σ).val • 1) (fun i => shift σ (s.log i) (s'.log i)) *
        (bettiMoment ι h).map (Int.castRingHom ℤ_[2]) := by
  apply bettiTensor_test p
  intro g
  let a (i : ι) := ProPath.of (g i)
  choose a' ha using fun i =>
    exists_gal_amid (hs (i,false)) (hs (i,true)) (a i)
  have galEq : (gal n σ s s').val *ᵥ profiniteTensor p n a = profiniteTensor p n a' := by
    simp only [gal, tensorFamily_val, profiniteTensor, piKronecker_mulVec]
    exact congrArg _ (funext fun i => gal1_proBet n (ha i))
  rw [← profiniteTensor_of, ← mulVec_mulVec, galEq, ← mulVec_mulVec,
    bettiMoment_profiniteTensor, bettiMoment_profiniteTensor, affMat_mulVec_evalVec, smul_mulVec, one_mulVec]
  exact congrArg _ (funext fun i => wind₂_gal (ha i))

end OAI.NumberTheory.Transcendence.Schanuel.Holonomy
