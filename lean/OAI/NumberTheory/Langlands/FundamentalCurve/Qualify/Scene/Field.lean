module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Contour
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.OpenFrame
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermDepth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-!
# Localizing contour integrals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


open _root_.MeasureTheory
variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {L : ℝ} (I : Box L)

private lemma preserves_time :
    MeasurePreserving (fun z : TimeGroup G => z.1.toAdd) (kappa G) volume :=
  preserving_toAdd.comp measurePreserving_fst

lemma field_small : kappa G (field I) ≠ ⊤ := by
  rw [show field I = (fun z : TimeGroup G => z.1.toAdd) ⁻¹' I.band.interior by rfl,
    FBand.interior, preserves_time.measure_preimage measurableSet_Ioo.nullMeasurableSet]
  simp

lemma ae_field :
    ∀ᵐ z ∂kappa G, z ∉ field I → I.profile z = 0 := by
  have h : ∀ᵐ x ∂volume, x ≠ I.band.hi := by simp [ae_iff]
  filter_upwards [preserves_time.quasiMeasurePreserving.ae h] with z hz
  intro bad
  rw [Box.profile_apply, ite_eq_right]
  exact fun mem => bad ⟨mem.1, lt_of_le_of_ne mem.2 hz⟩

variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C : R.N} {t : Tape P L} {v : Sight P D}

variable (s : Scene t C v) (Z : Gate L) {A : R.N}

lemma δ_field [GermRankAPI] (a b : Expr D A) :
    s.δ Z a b = t.mult * ∫ z in field Z.1, s.noise Z a b z ∂kappa G := by
  rw [δ_eq, setIntegral_eq_integral_of_ae_compl_eq_zero]
  filter_upwards [ae_field Z.1] with z hz
  intro hn
  have d : depth Z z = 0 := by rw [depth, delay, hz hn, zero_mul]
  have all (X : v.γ.Cut (R.ofN A) (depth Z z)) : X = ⊥ := by
    by_contra ne
    have h := lt_of_lt_of_le
      (rk_strictMono (lt_of_le_of_ne bot_le (Ne.symm ne))) (rk_mono le_top)
    rw [v.γ.rk_bot, v.γ.rk_top, d] at h
    simp at h
  rw [noise, all (s.here _ _ a), all (s.here _ _ b), dist_self, zero_div]

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
