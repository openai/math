module

public import OAI.NumberTheory.ShaFiniteness.Flags.MixRead
public import OAI.NumberTheory.ShaFiniteness.Arch.Recipe
public import OAI.NumberTheory.ShaAV.SF.Arch.Offset
public import OAI.NumberTheory.ShaAV.SF.Arch.Match
public import OAI.NumberTheory.ShaAV.SF.Arch.Lens
public import OAI.NumberTheory.ShaAV.SF.Arch.Bin

/- Modified from ShaFiniteness.Arch.Image; see also credits in ShaFiniteness. -/

/-!
# The image flag

Read separately at each place.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR Stage Obj ParamV ProbabilityTheory Photon

variable [FlagTheory.{1}]
    {u : ParamV} {D : ActDataV u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {n : ℕ} {w : ℝ} (c : Canvas t n w)
    {ι : Type} [Fintype ι] {b : Blocks t.Cut ι}

omit [FlagTheory] in
lemma grid_logV (d : ℕ) [NeZero d] :
    Real.log (Nat.card (u.Grid d)) = 2 * (u.dim:ℝ) * Real.log d := by
  simp [Nat.card_eq_fintype_card,GridV.card,Real.log_pow]

omit [FlagTheory] in
lemma grid_log_RV (u : ParamV) :
    Real.log (Nat.card (u.Grid u.R)) = 2 * u.base.h := by
  rw [grid_logV, show u.base.h = _ from u.h_eq, mul_assoc]

omit [FlagTheory] in
lemma grid_log_divV (u : ParamV) :
    Real.log (Nat.card (u.Grid u.R)) / u.base.h = 2 := by
  rw [grid_log_RV,div_eq_iff u.base.h_pos.ne']

variable {r : ι → TapeBits → u.Grid u.R}

lemma law_mixV [Nonempty ι] (hb : m.Splits b) (hr : ∀ i, Balanced (r i)) :
    displ 0 (b.mix (fun i => m.f u.base (r i))) = gaussianReal 0 2 := by
  rw [hb.law_mix_f u.base hr, t.rate_cut, grid_log_divV]; norm_num

@[money_unfold] def grainV (u : ParamV) (ρ : ℝ) :=
  u.base.ratio * (100 * (2 * u.h) * √√ρ)

include hm

lemma dist_mixV [Nonempty ι] (hb : m.Splits b) {s : ι → TapeBits → u.Grid u.R}
    (hr : ∀ i, Balanced (r i)) (hs : ∀ i, Balanced (s i))
    {ρ : ℝ} (h : ∀ i, prob (fun w => r i w ≠ s i w) ≤ ρ) :
    dist (b.mix (fun i => m.f u.base (r i))) (b.mix (fun i => m.f u.base (s i))) ≤ grainV u ρ := by
  simpa only [t.rate_cut, grid_log_RV, Real.sqrt_one, mul_one, grainV, ParamV.h] using
    hb.dist_mix_f_le u.base hm.tensor hr hs h

lemma splitsV (T : Tiles t.Reg ι)
    (hg : ∀ g i, Commute (t.act (Op.gate g)) (T.e i))
    (hs : ∀ {U}, t.Cheap U → t.Sp U → ∀ i, (T.e i).Stable U) :
    m.Splits T.blocks where
  fixed g i := by
    rw [hm.action,t.motion_apply,T.block]
    exact (Hom.Stable.range (hg g i)).map_eq (t.act_gate_bijective _).1
  fits_eval z r := (T.split _).mpr (hs (hm.cheap_eval z r) (hm.inv_eval z r))

namespace Canvas

lemma prism_splitsV : m.Splits c.prism.blocks :=
  splitsV hm _ c.gate_commute_prism (fun h => c.stable_prism h)

lemma mesh_splitsV (p : D.S ⟶ᵢ fixed ι) : m.Splits (c.mesh p).blocks :=
  splitsV hm _ (c.gate_commute_mesh p) (fun h => c.stable_mesh p h)

variable {x : TapeBits → u.Grid u.D} (hx : OrbitV (bins_dvdV u) x)

def pixelV (m : Meter (F t.Cut)) (x : TapeBits → u.Grid u.D) (v : D.View) :=
  m.f u.base (binV (bins_dvdV u) (D.lens v) x)

def imageV (m : Meter (F t.Cut)) (x : TapeBits → u.Grid u.D) :=
  c.prism.blocks.mix (pixelV m x)

include hx

omit hm [t.Valid] in
lemma ch_pixelV {I} (h : DependsOn x I) (v) : m.Ch I (pixelV m x v) :=
  m.ch_f u.base (hx.bin_balanced _) (h.map (snapV (bins_dvdV u) ∘ projectV (D.lens v)))

lemma cheap_pixelV (v r) : t.Cheap (cut (pixelV m x v) r) :=
  hm.cheap_ch (ch_pixelV hx (dependsOn_univ x) v) r

lemma inv_pixelV (v r) : t.Sp (cut (pixelV m x v) r) :=
  hm.inv_ch (ch_pixelV hx (dependsOn_univ x) v) r

lemma law_imageV : displ 0 (c.imageV m x) = gaussianReal 0 2 :=
  law_mixV (c.prism_splitsV hm) (fun v => hx.bin_balanced (D.lens v))

lemma size_imageV : size (c.imageV m x) ^ 2 = 2 := by
  have h := (c.prism_splitsV hm).size_mix_f_sq u.base (fun v => hx.bin_balanced (D.lens v))
  rw [grid_log_divV,t.rate_cut,one_mul] at h
  exact h

lemma act_imageV (g : Gate) :
    m.act g (c.imageV m x) = c.imageV m (fun w => x (g⁻¹ w)) := by
  rw [imageV,imageV,(c.prism_splitsV hm).act_mix]
  exact congrArg _ (funext fun _ => m.act_f_eq u.base (hx.bin_balanced _) g)

lemma gate_imageV {I} (d : DependsOn x I) {g : Gate} (hg : g.On Iᶜ) (r) :
    t.Stable (Op.gate g) (cut (c.imageV m x) r) := by
  refine hm.stable_gate_of_act ?_ r
  rw [imageV,(c.prism_splitsV hm).act_mix]
  exact congrArg _ (funext fun v => (ch_pixelV hx d v).fixed hg disjoint_compl_left)

omit hx hm in
lemma stable_imageV {a : t.Reg ⟶ₒ t.Reg} (h : ∀ v, Commute a (c.prism.e v)) {r}
    (s : ∀ v, a.Stable (cut (pixelV m x v) r)) :
    a.Stable (cut (c.imageV m x) r) := by
  rw [imageV, Blocks.cut_mix]
  exact Hom.Stable.iSup fun v => (Hom.Stable.range (h v)).inf (s v)

lemma pure_imageV {f : D.script.R} (hf : f.Good D.n) (hp : f.Pure) (hz : f.cost D.n ≤ 0) (r) :
    t.Stable f (cut (c.imageV m x) r) :=
  c.stable_imageV (c.act_commute_prism hf hp hz) (fun v => inv_pixelV hm hx v r hf hp)

lemma back_imageV (p r) : (c.back p).Stable (cut (c.imageV m x) r) :=
  c.stable_imageV (fun v => (c.commute_prism (c.retreat_rate p) v).symm)
    (fun v => c.stable_bracket (cheap_pixelV hm hx v r) (inv_pixelV hm hx v r) _)

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch
