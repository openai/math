module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Switch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.OpenFrame
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Tick
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Bar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermDepth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-!
# Switch error
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open MeasureTheory.Langlands

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {C : B.R.N}
variable {v : Sight B.P D}
variable [GermAPI]
variable {W : B.R.N}
variable {L : ℝ} {t : Tape B.P L} (s : Scene t C v)
variable (Z : Gate L)

omit [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
lemma dist_depth_le (hW : (B.R.ofN W).rank = 1) {d : ℝ} (hd : 0 ≤ d)
    (X Y : v.γ.Cut (B.R.ofN W) d) : dist X Y ≤ d := by
  rw [RankMetric.dist_eq_rdist, rdist_eq]
  have nn : 0 ≤ rk (X ⊓ Y) := (v.γ.rk_bot _ d).ge.trans (rk_mono bot_le)
  calc
    _ ≤ rk (X ⊔ Y) := sub_le_self _ nn
    _ ≤ rk (⊤ : v.γ.Cut (B.R.ofN W) d) := rk_mono le_top
    _ = d := by rw [v.γ.rk_top, hW, mul_one, max_eq_left hd]

variable (hW : (B.R.ofN W).rank = 1)
    {σ : Profile Unit} (le : Z.1.profile ≤ σ)
    {F E U : Set G} (h : MeasurableSet E) (bad : MeasurableSet (U \ F))
    (sub : F ⊆ E) (sub' : E ⊆ U)
    {a : SeedExpr D W} {ε : ℝ} (hε : 0 ≤ ε) (ha : Switch v σ F Uᶜ ε a)
include hW le sub sub' hε ha

lemma switch_noise (z : TimeGroup G) :
    s.noise Z (screen D W Z h) (ext a) z ≤ ε * Z.1.profile z + Z.1.bar bad z := by
  classical
  let d := depth Z z
  have hz := scale_pos z
  have hp := (Z.1.profile).nonneg_apply z
  have hd : 0 ≤ d := mul_nonneg hp hz.le
  apply (div_le_iff₀ hz).mpr
  rw [dist_comm, bar_value]
  split
  · refine (dist_depth_le hW hd ..).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hε hp)) hz.le
  rename_i ok
  rw [add_zero, mul_assoc]
  change dist (v.value d z a) _ ≤ ε * d
  rcases hd.eq_or_lt with hd' | hd'
  · exact (dist_depth_le hW hd ..).trans (by rw [← hd', mul_zero])
  have small : d ≤ σ (z.1, ()) * scale z := by
    refine mul_le_mul_of_nonneg_right ?_ hz.le
    -- time profile
    exact (show Z.1.profile z = Z.1.profile (z.1, ()) by
      rw [Box.profile_apply, Box.profile_apply]).le.trans (le _)
  rw [screen, tick_here, bar_value]
  obtain ⟨hi, lo⟩ := ha z d hd' small
  split
  · rename_i miss
    rw [v.γ.mark_of_ge _ (le_refl d)]
    exact lo (fun mem => ok ⟨mem, fun f => miss (sub f)⟩)
  · rename_i get
    rw [zero_mul, v.γ.mark_of_nonpos _ _ le_rfl]
    exact hi (by
      by_contra hn
      exact ok ⟨sub' (not_not.mp get), hn⟩)

include bad
open _root_.MeasureTheory in
lemma switch_δ :
    s.δ Z (screen D W Z h) (ext a) ≤
      t.mult * (ε * Z.1.mass + Z.1.mass * (haarProb G).real (U \ F)) := by
  rw [δ_eq]
  apply mul_le_mul_of_nonneg_left _ s.mult.le
  have he := (Z.1.profile (G := G)).integrable.const_mul ε
  have hb := (Z.1.bar bad).integrable
  calc
    _ ≤ ∫ z, ε * Z.1.profile z + Z.1.bar bad z ∂kappa G :=
      integral_mono (s.integrable ..) (he.add hb) (s.switch_noise Z hW le h bad sub sub' hε ha)
    _ = _ := by
      rw [integral_add he hb, integral_const_mul, ← Profile.mass,
        ← Profile.mass, Box.mass_profile, Box.mass_bar]

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene
