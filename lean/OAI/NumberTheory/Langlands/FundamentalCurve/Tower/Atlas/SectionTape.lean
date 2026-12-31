module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagLength
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.RectangularProfile
import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Many thin slots read a common section cut
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas

open Filter TimeGroup
open scoped Ac Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {J : Type} [Finite J] (A : T.Atlas) [A.Valid] {y i : J} {X : B.R.N}

section Rank

variable [HaveVertical] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

theorem high_section {x : (T.prod J).pred X} {k : ℝ} (hx : T.SlopeLower y x k)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ w : NNReal in atTop,
      A.tape.mult * w * (rk x - ε) ≤ rk (A.sections y w.property x) := by
  let c := max (-k) 0
  have he : Tendsto (fun w : NNReal => (w : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [he.eventually (eventually_ge_atTop c),
    he.eventually (eventually_ge_atTop (c * rk x / ε))] with w h h'
  let f : Profile T.K := Profile.slab 0 1 (w - c)
  have ef : f.mass = w - c := by
    simp [f, Profile.mass_slab, sub_nonneg.mpr h]
  have hf : f.mass ≤ w := ef.le.trans (sub_le_self _ (le_max_right _ _))
  have hf' : f.mass ≤ w + k := ef.le.trans (by linarith [show -k ≤ c from le_max_left ..])
  have l := A.verticalLaws y
  have p := l.ready hf
  have e := p.rk_wCut x
  change _ = _ * f.mass * _ + _ at e
  rw [l.generated hf hx hf', ef, l.mult] at e
  have hm := p.mult_pos
  rw [l.mult] at hm
  calc
    _ = A.tape.mult * (w * (rk x - ε)) := mul_assoc ..
    _ ≤ A.tape.mult * ((w - c) * rk x) :=
      mul_le_mul_of_nonneg_left (by linarith [(div_le_iff₀ hε).mp h']) hm.le
    _ ≤ _ := by
      let D := (A.vertical y).den w f X
      rw [← mul_assoc]
      apply le_of_add_le_add_right (a := rk D)
      rw [← e, ← rk_sup_add_rk_inf]
      exact le_add_of_nonneg_right (RankPP.rk_nonneg _ _)
end Rank

/-- A single horizontal code on a tape, adapted to a given product
cut x. It has almost the expected rank, respects passive symmetries,
and projects approximately into the residue at z times the scalar
slot, on **every grade with thin increment near z**.
-/
structure IsCode (y i : J) (x : (T.prod J).pred X) (ε c : ℝ) (w : NNReal)
    (U : (T.prod J).pred (X ⊗ₒ A.tapeWire w)) : Prop where
  horizontal : (T.const y).mem U
  passive (v) : v y = 1 → T.act v x = x → T.act v U = U
  rank : A.tape.mult * w * (rk x - ε) ≤ rk U
  reads {a b : Profile T.K} (hab : a ≤ b) (hb : b.mass ≤ w)
      (hc : ∀ u, (b-a) u ≤ c)
      (h : ∀ u, (b-a) u ≠ 0 → dist (T.actAt y u x) x ≤ c) (z) :
    gap ((U ⊔ (A.arc y i).den w (b.right z) X) ⊓ (A.arc y i).den w (a.right z) X)
      ((A.arc y i).capsule w (a.right z) (b.right z) (T.residue y i z x)) ≤
        A.tape.mult * (b-a).mass * ε

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
variable [T.ProductLaws]

theorem sectionTape (hi : i ≠ y) (x : (T.prod J).pred X) (ε : ℝ) (hε : 0 < ε) :
    ∃ c > (0:ℝ), ∀ᶠ w : NNReal in atTop, ∃ U, A.IsCode y i x ε c w U := by
  obtain ⟨p, hp, -, hsl, ha⟩ := T.canSmooth y X
  have hε4 : 0 < ε/4 := by positivity
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp (hp x)) _ hε4).exists
  have l := A.diagArcLaws hi
  obtain ⟨c, hc, h⟩ := (A.verticalLaws y).thin (p n x) _ (half_pos hε)
  refine ⟨min c (ε/4), lt_min hc hε4, ?_⟩
  filter_upwards [A.high_section (hsl n x) (ε/4) hε4] with w hw
  have hm := (l.ready (show (0 : Profile T.K).mass ≤ w by simp)).mult_pos
  rw [l.mult] at hm
  refine ⟨A.sections y w.property (p n x), A.sections_const _ _ _, ?_, ?_, ?_⟩
  · intro v hv hx
    rw [← A.sections_act hv, ← ha n x v (by rw [hv, scale_one]), hx]
  · apply le_trans _ hw
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hm.le w.property)
    rw [dist_eq_rdist] at hn
    linarith [(abs_le.mp (abs_rk_sub_le_rdist (p n x) x)).1]
  · intro a b hab hb hc' hdist z
    have hz : (b.right z).mass ≤ w := (b.mass_right z).le.trans hb
    have hle := sup_le (l.sections_le hz (p n x)) ((l.ready hz).den_le_wCut _)
    apply le_trans (gap_mono_left (inf_le_inf hle le_rfl) _)
    apply le_trans (gap_le_rdist _ _)
    change rdist ((A.arc y i).gCut _ _ _ (p n x)) _ ≤ _
    rw [← dist_eq_rdist, ← l.residue_gCut hab hb, ← l.residue_capsule hab hb]
    apply le_trans (((T.diagLaws hi).tangent z).dist_le _ _)
    rw [show ε = ε/2 + ε/2 by ring]
    refine h hab hb (fun u => le_trans (hc' u) (min_le_left ..)) x _ ?_
    intro u hu
    apply le_trans (dist_triangle _ (T.actAt y u x) _)
    rw [WireSys.Emb.dist_app]
    linarith [le_trans (hdist u hu) (min_le_right ..)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas
