module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Beacon
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.SensorPatch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Sight.Print

/-!
# Switch approximation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {C : B.R.N}
variable (v : Sight B.P D)
variable [GermAPI] [TangentAPI] [SlopeTensor B.R] [B.R.Coherent]
variable {W : B.R.N}

def Switch (σ : Profile Unit) (hi lo : Set G) (ε : ℝ) (a : SeedExpr D W) : Prop :=
  ∀ (z : TimeGroup G) (d), 0 < d → d ≤ σ (z.1, ()) * scale z →
    (z.2 ∈ hi → dist (v.value d z a) ⊤ ≤ ε * d) ∧
    (z.2 ∈ lo → dist (v.value d z a) ⊥ ≤ ε * d)

lemma switch (press : Press C W)
    (hc : (B.R.ofN C).rank = 1) (hd : IsCover B D) (sync : Sync D v.γ v.θ)
    (st : Stage B D C)
    (σ : Profile Unit) {F U : Set G} (hf : IsCompact F) (hu : IsOpen U)
    (sub : F ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : SeedExpr D W, Switch v σ F Uᶜ ε a := by
  obtain ⟨p, _, b, h⟩ := beacon (ContinuousMonoidHom.id G) st hf hu sub
  change Radio p F Uᶜ b at h
  obtain ⟨M, hM, η, hη, band⟩ := Radio.band hc hd sync h
  have hb := h.pos
  have bound := h.bound
  obtain ⟨w, hw, hw'⟩ := Polarize.separate (b := 2*b) hb.le (by linarith)
    (by linarith) hε
  obtain ⟨K, hK⟩ := σ.bdd
  let u := Multiplicative.ofAdd (Real.log (M * max 1 K))
  refine patch_time v σ (W := W) (fun z d X =>
    (z.2 ∈ F → dist X ⊤ ≤ ε * d) ∧ (z.2 ∈ Uᶜ → dist X ⊥ ≤ ε * d)) η hη ?_
  intro x
  refine ⟨printSeed press (p.seed x u).expr w, ?_⟩
  intro z hz d hpos le
  have pay : M * d ≤ Real.exp u.toAdd * scale z := by
    calc
      _ ≤ M * (σ (z.1, ()) * scale z) := by gcongr
      _ ≤ M * (max 1 K * scale z) := by
        gcongr
        · exact (scale_pos _).le
        · exact (Real.le_norm_self _).trans ((hK _).trans (le_max_right ..))
      _ = _ := by
        have : 0 < max 1 K := lt_of_lt_of_le zero_lt_one (le_max_left ..)
        rw [← mul_assoc, show Real.exp u.toAdd = M * max 1 K from
          Real.exp_log (by positivity)]
  constructor
  · intro hk
    have peak := (band x u z hz d hpos pay).1 hk
    exact (v.print_one z press hc hpos ⟨by linarith, by linarith⟩ peak w).trans
      (mul_le_mul_of_nonneg_right (by linarith) hpos.le)
  · intro hk
    have peak := (band x u z hz d hpos pay).2 hk
    exact (v.print_zero z press hc hpos ⟨hb.le, by linarith⟩ peak w).trans
      (mul_le_mul_of_nonneg_right hw.le hpos.le)

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
