module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateSelection
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.ScalarExtension

/-!
# Matching prices on rational tensors

A few structural facts for the selection interface. In particular any
lift of the local price as in IteratedPeriods is suitable.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open ExactCosts Tensor Arith EmbeddingLaw MeasureTheory Filter Topology
attribute [local instance] Arith.primes_fact

variable {f : ValuationType} {v : RPlace} {t : ℝ}

lemma Matches.arch (P : Thermal t) : Matches .arch (v := none) P P :=
  fun _ _ => rfl

lemma Matches.lift [PadicSchanuel.LocalWeights.HasFullValueGroup] {p : Nat.Primes} (L : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.LocalPriceExtension p.val) (box : DenseValueField)
    (P : Warm (some p) t) : Matches (.frost box) (L.up P) P := by
  intro X _ _ M x
  simpa only [Function.comp_def, map_ratCast] using! L.eq P M (fun i => (x i : ℂ_[p.val]))

lemma exists_Matches (ext : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPriceExtension) (v : RPlace) :
    ∃ f : ValuationType, f.Armed ∧ ∀ {t : ℝ} (Q : Warm v t), ∃ P : f.Price t, Matches f P Q := by
  cases v with
  | none => exact ⟨.arch, ValuationType.armed_arch, fun Q => ⟨Q,Matches.arch Q⟩⟩
  | some p =>
    obtain ⟨_,⟨L⟩⟩ := ext p.val
    exact ⟨.frost .full, fun _ _ => trivial, fun Q => ⟨_,Matches.lift L _ Q⟩⟩

/-- Same rational norm. -/
def Here (f : ValuationType) (v : RPlace) : Prop :=
  ∀ q : ℚ, f.v (q : ℂ) = ‖(q : completedAt v)‖

lemma Matches.here {P : f.Price t} {Q : Warm v t} (h : Matches f P Q) : Here f v := by
  have ht : 0 < t := by
    cases v
    · exact Thermal.tpos Q
    · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.tpos Q
  intro q
  apply (Real.rpow_left_inj (f.v.nonneg _) (norm_nonneg _) ht.ne').mp
  let L := Layout.atom (0 : Plane) Unit
  refine Eq.trans ?_ ((h L (fun _ => q)).trans ?_)
  · symm
    cases f
    · exact Thermal.const ..
    · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.const ..
  · cases v
    · exact Thermal.const ..
    · exact OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.const ..

lemma Here.nat (h : Here f v) (d : ℕ) : f.v (d : ℂ) = ‖(d : completedAt v)‖ := by
  simpa only [Rat.cast_natCast] using h (d : ℚ)

lemma Here.arch_iff (h : Here f v) : f = .arch ↔ v = none := by
  have e := h.nat 2
  constructor
  · rintro rfl
    cases v with
    | none => rfl
    | some p =>
      change ‖((2:ℕ) : ℂ)‖ = _ at e
      norm_num only [Complex.norm_natCast, Nat.cast_ofNat] at e
      have : ‖(2 : ℂ_[p.val])‖ ≤ 1 := by
        simpa using! (show OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν ((2:ℕ) : ℂ_[p.val]) ≤ 1 from
          (PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ultrametric.apply_natCast_le_one (map_zero_le PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν 1) (map_one PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν)))
      exact False.elim (not_lt_of_ge (e.trans_le this) (by norm_num))
  · rintro rfl
    cases f with
    | arch => rfl
    | frost box =>
      have g : ‖((2:ℕ) : completedAt none)‖ = 2 := by
        change ‖((2:ℕ) : ℂ)‖ = 2
        norm_num
      exact False.elim (not_lt_of_ge
        ((e.trans g).symm.trans_le (PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ultrametric.apply_natCast_le_one (map_zero_le PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν 1) (map_one PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν))) (by norm_num))

lemma Here.allows {p : Nat.Primes} (h : Here f (some p)) (d : ℕ) :
    f.Allows d ↔ p.val.Coprime d := by
  cases f with
  | arch => cases h.arch_iff.mp rfl
  | frost box =>
    rw [ValuationType.allows_frost]
    change (ValuationType.frost box).v _ = _ ↔ _
    rw [h.nat]
    change ‖(d : ℂ_[p.val])‖ = _ ↔ _
    rw [← map_natCast (algebraMap ℚ_[p.val] ℂ_[p.val]), norm_algebraMap',
      Padic.norm_natCast_eq_one_iff]

variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {s : Set RPlace} (D : Roof K s)

lemma isClosed_cool (v : RPlace) (t : ℝ) : IsClosed {Q : Warm v t | Cool D Q} := by
  unfold Cool
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (Warm.continuous_ρ _ continuous_id continuous_const) continuous_const

lemma joint_cool (ht : 0 < t) (hv : v ∈ s) :
    ∀ᵐ z ∂(D.sheet t ht).joint v hv, Cool D z.2 := by
  rw [Sheet.joint]
  refine (Measure.ae_compProd_iff ?_).mpr ?_
  · exact measurable_snd (isClosed_cool D v t).measurableSet
  apply Eventually.of_forall
  intro σ
  exact mem_of_superset Measure.support_mem_ae fun _ h => Cool.of_supported h

variable {D}
lemma Ceiling.here {ι : Type} {C : PriceSystem ι} (h : Ceiling D v C) : Here C.fire v :=
  let ⟨_,_,_,e⟩ := h.exists
  Matches.here e

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
