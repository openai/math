module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.AssignmentDisplacement

/-!
# Shear displacement

 Following Estimates G10. Compare signed swap
arguments for registers, e.g. OAI.NumberTheory.Transcendence.Schanuel.Tail.Cap.
The matrixGerm-of-single is from K.Light.WideTurn (inside a proof).
Tiny matrix facts throughout are standard of course,
also occurring in many prior efforts (e.g. shear as unit by det = 1).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

open FullBand
variable {Ω I : Type}

lemma flicker_tv (u : Ultrafilter Ω) [DecidableEq I] (i j : I) (z : Ω → ℂ) :
    matrixGerm u (fun ω => transvection i j (z ω)) = transvection i j (seqGerm u z) := by
  simp only [transvection,matrixGerm_add,matrixGerm_one]
  congr 1
  ext a b
  simp_rw [matrixGerm_apply,single_apply]
  split <;> rfl

variable [Fintype I] [DecidableEq I] {i j : I}

lemma unit_tv {R : Type*} [CommRing R] (ne : i ≠ j) (z : R) :
    IsUnit (transvection i j z) := by
  rw [isUnit_iff_isUnit_det,det_transvection_of_ne _ _ ne]; exact isUnit_one

variable [Digit] {B : Batch Ω} [B.VanishingBatch] {t : Therm} [FullBand.Scalars] [StateSpace.ComplexFacts]

lemma length_tv (ne : i ≠ j) (z : UltraGerm B.U ℂ) (x : ComplexBand B t I) :
    (actByGerm (transvection i j z) x).length = x.length := by
  induction z using Germ.inductionOn with
  | _ z =>
    change (actByGerm (transvection i j (seqGerm _ z)) x).length = _
    rw [← flicker_tv, jack_flicker (by rw [flicker_tv]; exact unit_tv ne _),
      length_wire (.of_forall fun _ => unit_tv ne _)]
    simp [det_transvection_of_ne _ _ ne]

variable [StateSpace.TensorFacts] [StateSpace.ActBlockLaw]

/-- Tested on one comparable pair in any lineup:
flowing from hotter to colder. -/
lemma swing (ne : i ≠ j) {w z : UltraGerm B.U ℂ} (rel : w * z = -1)
    (x : I → ComplexBand B t Unit) (le : x i ≤ x j)
    (cold : pin w (x i) ≤ x i) (hot : pin z (x j) ≤ x j) :
    (cfamily x).sq (actByGerm (transvection i j z) (cfamily x)) =
      2 * (x i).sq (x j) := by
  let u := transvection j i w
  let v := transvection i j z
  have sweep : actByGerm u (actByGerm v (cfamily x)) = cfamily (x ∘ Equiv.swap i j) := by
    apply eq_of_length_le
    · rw [← jack_mul (unit_tv ne.symm w) (unit_tv ne z)]
      apply jack_cfamily_le ((unit_tv ne.symm w).mul (unit_tv ne z))
      intro a b nz
      rw [Function.comp_apply]
      by_cases h : a = j
      · subst a
        rw [transvection_mul_apply_same] at nz ⊢
        by_cases hb : b = i
        · subst b; simpa [transvection,ne.symm,ne] using cold
        by_cases hb' : b = j
        · subst b; simp [transvection,ne,rel] at nz
        simp [transvection,Ne.symm hb,Ne.symm hb',ne] at nz
      rw [transvection_mul_apply_of_ne _ _ _ _ h] at nz ⊢
      by_cases h' : a = i
      · subst a
        by_cases hb : b = i
        · subst b; simpa [transvection,ne,ne.symm] using le
        by_cases hb' : b = j
        · subst b; simpa [transvection,ne] using hot
        simp [transvection,Ne.symm hb,Ne.symm hb'] at nz
      have e : a = b := by
        by_contra hne; simp [transvection,hne,Ne.symm h'] at nz
      subst b
      rw [Equiv.swap_apply_of_ne_of_ne h' h]
      simp [transvection,Ne.symm h']
    · rw [length_tv ne.symm,length_tv ne,length_cfamily,length_cfamily]
      exact le_of_eq (Equiv.sum_comp (Equiv.swap i j) (fun a => (x a).length))
  have fix : actByGerm u (cfamily x) = cfamily x := jack_tv_cfamily x ne w fun _ => cold.trans le
  rw [← sq_jack (unit_tv ne.symm w), fix, sweep, sq_cfamily, two_mul,
    ← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset I))]
  · rw [Finset.sum_pair ne, Function.comp_apply, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right,(x j).sq_comm]
  · intro a _ ha
    simp only [Finset.mem_insert, Finset.mem_singleton,not_or] at ha
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ha.1 ha.2,sq_self]

namespace Station.Ready

variable {S : Station B t} {P : PairGauge} {σ : ℕ → ℝ}

lemma swing_icon (h : S.Ready P σ) (X : S.AdaptedOrientations I) (s) (ne : i ≠ j)
    (le : X.deg s i ≤ X.deg s j) {z : Ω → ℂ} (hz : ∀ᶠ ω in B.U, ‖z ω‖ = 1) :
    (X.part s).sq ((X.part s).wire (X.shear i j z)) =
      2 * (S.edge s (X.deg s i)).sq (S.edge s (X.deg s j)) := by
  let w : Ω → ℂ := fun ω => -(z ω)⁻¹
  have hw : ∀ᶠ ω in B.U, ‖w ω‖ = 1 := hz.mono fun ω e => by simp [w,e]
  have rel : seqGerm B.U w * seqGerm B.U z = -1 := Germ.coe_eq.mpr (hz.mono fun ω e => by
    change -(z ω)⁻¹ * z ω = -1
    rw [neg_mul,inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [e]; exact one_ne_zero))])
  have downward {v : Ω → ℂ} (hv : ∀ᶠ ω in B.U, ‖v ω‖ = 1) (a) :
      pin (seqGerm B.U v) (S.edge s (X.deg s a)) ≤ S.edge s (X.deg s a) := by
    refine pin_le h.trace (h.node_mx (side_in s (X.range s a) base_mem)) ?_
      (S.K.log.sub_of_bounded 1 (hv.mono fun _ e => e.le))
    intro eq
    obtain ⟨ω,e,r⟩ := (hv.and (Germ.coe_eq.mp eq)).exists
    change v ω = 0 at r
    simp [r] at e
  have shear : matrixGerm B.U (X.shear i j z) = matrixGerm B.U X.frame *
      transvection i j (seqGerm B.U z) * (matrixGerm B.U X.frame)⁻¹ := by
    unfold AdaptedOrientations.shear
    rw [matrixGerm_mul, matrixGerm_mul, flicker_tv, flicker_inv]
  have a := X.clear.unit
  have d := X.clear.inv.unit
  have c := unit_tv ne (seqGerm B.U z)
  rw [AdaptedOrientations.part, ← jack_flicker a, ← jack_flicker (by rw [shear]; exact (a.mul c).mul d),
    shear, jack_mul (a.mul c) d, jackL a, jack_mul a c, sq_jack a]
  exact swing ne rel _ (h.edge_le s (X.range s i) (X.range s j) le)
    (downward hw i) (downward hz j)

end Station.Ready
end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
