module

public import OAI.NumberTheory.Langlands.Tiling
public import OAI.NumberTheory.Langlands.LatticeModifications.RepLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Retina

/-! Lie chart from a coordinate projection of the ambient matrix. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
open Matrix Rep Filter _root_.Topology Module
open scoped Matrix.Norms.Operator

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

private def Control (v : LieChoice S) : Prop :=
  ∃ B > 0, ∀ᶠ g in 𝓝 1, ‖(S.offsetW g).val - 1‖ ≤ B * ‖v.cubeChart.coord g‖

private lemma coord_mul (v : LieChoice S) (hc : S.Control v) :
    let c := v.cubeChart.coord
    ∃ B > 0, ∀ᶠ z in 𝓝 (1, 1), ‖c (z.1 * z.2) - (c z.1 + c z.2)‖ ≤ B * ‖c z.1‖ * ‖c z.2‖ := by
  intro c
  obtain ⟨K, hK, h⟩ := hc
  obtain ⟨D, hD, b⟩ := (S.gaze v.src v.dst).isBoundedLinearMap.bound
  refine ⟨D * K * K, by positivity, ?_⟩
  filter_upwards [(continuous_fst.tendsto _).eventually h,
    (continuous_snd.tendsto _).eventually h] with z ha hb
  have e (g) : c g = S.gaze v.src v.dst ((S.offsetW g).val - 1) := rfl
  conv_lhs =>
    simp only [e]
    rw [map_mul, Units.val_mul, ← map_add, ← map_sub,
      show ∀ x y : Matrix S.Main S.Main ℝ,
        x*y-1-(x-1+(y-1))=(x-1)*(y-1) from fun _ _ => by rw [sub_mul, mul_sub, one_mul, mul_one]; abel]

  rw [show D * K * K * ‖c z.1‖ * ‖c z.2‖ = D * ((K * ‖c z.1‖) * (K * ‖c z.2‖)) by ring]
  exact (b _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans
    (mul_le_mul ha hb (norm_nonneg _) (by positivity))) hD.le)

variable {S}

public lemma of_sees [Plaque.Tiling] {src dst} (hi : S.Sees src dst) :
    ∃ a : S.LieChoice, a.OK ∧ a.src = src ∧ a.dst = dst := by
  obtain ⟨b, near, right, hb⟩ := (S.surface src dst).make (by rw [rawLie_one]; exact hi)
  let v : S.LieChoice := ⟨src, dst, b, 1, one_pos⟩
  have hz : v.cubeChart.coord 1 = 0 := (S.surface src dst).zero
  have z : b 0 = 1 := (congrArg b hz.symm).trans near.self_of_nhds
  have cont : Continuous v.cubeChart.coord :=
    (S.gaze src dst).continuous.comp
      ((Units.continuous_val.comp S.recipe_offset_embed.continuous).sub continuous_const)
  have control : S.Control v := by
    have d : DifferentiableAt ℝ (fun y => (S.offsetW (b y)).val) 0 := by
      simp only [← ambientW_rawLie]
      refine DifferentiableAt.comp 0 (g := S.ambientW) ?_ (hb.differentiableAt (by decide))
      rw [z, rawLie_one]
      exact S.smoothW.differentiableAt (by decide)
    obtain ⟨B, hB, e⟩ := d.hasFDerivAt.isBigO_sub.exists_pos
    have t := cont.tendsto 1
    rw [hz] at t
    refine ⟨B, hB, ?_⟩
    filter_upwards [near, t.eventually e.bound] with g hg p
    change b (v.cubeChart.coord g) = g at hg
    simpa [hg, z] using p
  have hv : v.cubeChart.Local := by
    refine ⟨hz, cont, ?_, near, right, S.coord_mul v control⟩
    exact (hb.eventually (by decide)).mono fun _ p =>
      S.rawLie_embed.isInducing.continuousAt_iff.mpr p.continuousAt
  obtain ⟨c, hc, h⟩ := hv.exists_density (Offset.Haar S.n F S.b)
  exact ⟨{v with c, pos := hc},
    ⟨⟨⟨hv.1, hv.2, hv.3, hv.4, hv.5, hv.6⟩, h⟩, S.recipe_offset_embed, control⟩, rfl, rfl⟩

variable (S)

public lemma recipe_lie [Plaque.Tiling] : S.OkLie := by
  obtain ⟨_, _, hi⟩ := S.sees_some
  obtain ⟨a, h, _⟩ := of_sees hi
  exact S.okLie_of_exists ⟨a, h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
