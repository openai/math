module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.KummerAction
public import OAI.NumberTheory.Transcendence.IteratedPeriods.ArithmeticLineVariation
import OAI.NumberTheory.Transcendence.IteratedPeriods.PuncturedLinePaths
import OAI.Analysis.Nash.Operations

/-!
# Rank-two Kummer variation

The family uses the puncture at −1. Its Betti monodromy is unipotent
with the winding number as its only off-diagonal entry. The central
Tate vector is cyclic and its étale action is cyclotomic.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.KummerVariation

open Matrix Groups Filter Topology KummerPath OAI.Analysis.Nash
open scoped unitInterval

local notation "D" => Fin 2


variable {ι : Type}

def family (x : ι → ℂ) : PuncturedLineFamily x where
  U := Set.univ
  center := trivial
  isOpen := isOpen_univ
  m := 1
  pole _ _ := -1
  simple _ _ := fun _ _ _ => Subsingleton.elim _ _
  not_zero _ _ := by rintro ⟨_,h⟩; simp at h
  cont := continuousOn_const

variable {x : ι → ℂ}

lemma avoidsPole_iff (y : ι → ℂ) (z) :
    (family x).AvoidsPole y z ↔ 1 + z ≠ 0 := by
  simp [PuncturedLineFamily.AvoidsPole, family, Set.range_const, eq_neg_iff_add_eq_zero, add_comm]

lemma valid_iff (y : ι → ℂ) {a b} (p : Path a b) :
    (family x).Valid y p ↔ KummerPath.AvoidsPole p.toContinuousMap :=
  forall_congr' fun _ => avoidsPole_iff ..

lemma isBasedPath_iff (y : ι → ℂ) (p : C(I,ℂ)) :
    (family x).IsBasedPath y p ↔ p 0 = 0 ∧ KummerPath.AvoidsPole p :=
  and_congr_right (fun _ => forall_congr' fun _ => avoidsPole_iff ..)

def variation (x : ι → ℂ) (k : ℤ) : PuncturedLineVariation (family x) D where
  wt := weight
  mon _ p := kummerShear (k * winding p)
  mon_mul y p q hp hq := by
    rw [valid_iff] at hp hq
    rw [winding_trans hp hq, kummerShear_mul, mul_add, add_comm]
  mon_loc y p hp := by
    rw [valid_iff] at hp
    filter_upwards [continuous_snd.continuousAt.eventually (eventually_eq_winding hp)] with pq e
    rw [e]
  hod _ p := hodgeAction (logarithmicShift k p)
  continuous_hod := by
    intro c hc
    have hd := continuousAt_logDisplacement ((isBasedPath_iff ..).mp hc).2
    have hl : ContinuousAt (logarithmicShift k) c.2 := continuousAt_const.mul (hd.div_const _)
    exact (continuous_hodgeAction.continuousAt.comp (hl.comp continuous_snd.continuousAt)).continuousWithinAt
  intertwine y _ p q hp hq t := by
    rw [valid_iff] at hp hq
    dsimp only
    rw [map_kummerShear, kummerShear_mul_hodgeAction, Int.coe_castRingHom]
    dsimp only
    rw [Int.cast_mul, ← logDisplacement_div_tatePeriod_eq_winding (hp.trans hq.symm), logDisplacement_trans hp hq.symm, logDisplacement_symm hq]
    unfold logarithmicShift
    ring_nf
  adapted _ _ _ := isWeightAdapted_hodgeAction _

/-! ## Étale action -/

open Curves

def cyclotomicAction (g : GalC) := tateScaling (cyclotomicCharacter ℂ 2 g)

lemma intertwinesProfiniteMonodromy (y : ι → ℂ) (g : GalC) : (variation x 1).IntertwinesProfiniteMonodromy y g (cyclotomicAction g) := by
  let L := (family x).line y
  have e : L.d = 1 + Polynomial.X := by
    simp [L, PuncturedLineFamily.line, family, Line.punctured, add_comm]
    change (1 + Polynomial.X) ^ (Finset.univ : Finset (Fin 1)).card = _
    rw [Finset.card_univ, Fintype.card_fin, pow_one]
  have ht : IsUnit (1 + L.t) := by
    have := L.d_unit
    rw [e, map_add, map_one] at this
    exact this
  let _ := Algebra.compHom L.R (algebraMap ℚ ℂ)
  unfold PuncturedLineVariation.IntertwinesProfiniteMonodromy
  intro _ s cast u u' hu hu'
  have val {j : ℂ →+* ℂ} {v : Sol j L.R} (h : v L.t = 0) (p : Path v v) (w : ι → ℂ) :
      kummerShear (padicWinding ht (.of (.mk p))) = cast ((variation x 1).mon w (projectLoop h p)) := by
    dsimp only [cast, variation]
    rw [one_mul, map_kummerShear, padicWinding_of ht p (projectLoop h p)]
    · rfl
    · intro i
      rw [map_add, map_one]
      rfl
  refine ⟨fun p => kummerShear (padicWinding ht p), fun p => kummerShear (padicWinding ht p),
    continuous_kummerShear.comp (continuous_padicWinding _), continuous_kummerShear.comp (continuous_padicWinding _),
    fun p => val hu p y, fun p => val hu' p _, fun p q rel => ?_⟩
  dsimp only
  rw [cyclotomicAction, tateScaling_mul_kummerShear, padicWinding_gal ht rel]
  rfl

/-! ## ArithmeticLineVariation -/

lemma span_monodromy_cyclicVector : Submodule.span ℤ {v | ∃ p, (family x).Valid x p ∧
    v = ((variation x 1).mon x p).val *ᵥ Pi.single 0 1} = ⊤ := by
  let S := Submodule.span ℤ {v | ∃ p, (family x).Valid x p ∧
    v = ((variation x 1).mon x p).val *ᵥ Pi.single 0 1}
  have mem (n : ℤ) : ![1,n] ∈ S := by
    obtain ⟨p,h,w⟩ := exists_winding n
    refine Submodule.subset_span ⟨p,(valid_iff ..).mpr h,?_⟩
    dsimp only [variation]
    rw [one_mul, w, kummerShear_val, mulVec_single_one]
    funext i; fin_cases i <;> simp
  apply top_unique
  intro v _
  rw [show v = ![1,v 1] + (v 0 - 1) • ![1,0] from by
    funext i; fin_cases i <;> simp]
  exact S.add_mem (mem _) (S.smul_mem _ (mem _))

lemma tateScaling_mulVec_cyclicVector {R : Type} [CommRing R] (u : Rˣ) :
    (tateScaling u).val *ᵥ (fun i => (((Pi.single 0 1 : Fin 2 → ℤ) i) : R)) =
      fun i => (((Pi.single 0 1 : Fin 2 → ℤ) i) : R) := by
  funext i
  rw [tateScaling_eq_diagonal, mulVec_diagonal]
  fin_cases i <;> simp

def arithmeticVariation [Fintype ι] (x : ι → ℂ) : ArithmeticLineVariation (family x) D where
  toPuncturedLineVariation := variation x 1
  q := 0
  cyclicTateVector := Pi.single 0 1
  eigen y _ := by
    apply mem_hodgeSpace.mpr
    intro t
    dsimp only [variation]
    rw [logarithmicShift_zero, hodgeAction_zero, tateScaling_mulVec_cyclicVector]
    simp [hodgeChar_apply]
  spans := span_monodromy_cyclicVector
  deck _ := cyclotomicAction
  aux := {fun _ => -1}
  finite_aux := Set.finite_singleton _
  nash := by rintro f (rfl : f = _); exact NashAt.one.neg
  pole_mem _ := rfl
  natural y g _ _ _ := intertwinesProfiniteMonodromy y g
  fixed _ _ _ _ _ := by rw [pow_zero, one_smul]; exact tateScaling_mulVec_cyclicVector _

end OAI.NumberTheory.Transcendence.IteratedPeriods.KummerVariation
