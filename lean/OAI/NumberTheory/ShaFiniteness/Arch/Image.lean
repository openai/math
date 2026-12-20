module

public import OAI.NumberTheory.ShaFiniteness.Flags.MixRead
public import OAI.NumberTheory.ShaFiniteness.Arch.Recipe
public import OAI.NumberTheory.ShaFiniteness.Arch.Offset
public import OAI.NumberTheory.ShaFiniteness.Arch.Match
public import OAI.NumberTheory.ShaFiniteness.Arch.Lens
public import OAI.NumberTheory.ShaFiniteness.Arch.Bin

/-!
# The image flag

Read separately at each place.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits EC NSA OAI.NumberTheory.HeckeWeil.AR Stage Obj Param ProbabilityTheory Photon

variable [FlagTheory.{1}]
    {u : Param} {E : Geo} {D : ActData E u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {n : ℕ} {w : ℝ} (c : Canvas t n w)
    {ι : Type} [Fintype ι] {b : Blocks t.Cut ι}

omit [FlagTheory] in
lemma grid_log (d : ℕ) [NeZero d] :
    Real.log (Nat.card (Grid d)) = 2 * Real.log d := by
  simp [Nat.card_eq_fintype_card,Grid.card,Real.log_pow]

omit [FlagTheory] in
lemma grid_log_div (u : Param) :
    Real.log (Nat.card (Grid u.r)) / u.h = 2 := by
  rw [grid_log,div_eq_iff u.h_pos.ne']
  rfl

variable {r : ι → TapeBits → Grid u.r}

lemma law_mix [Nonempty ι] (hb : m.Splits b) (hr : ∀ i, Balanced (r i)) :
    displ 0 (b.mix (fun i => m.f u (r i))) = gaussianReal 0 2 := by
  rw [hb.law_mix_f u hr, t.rate_cut, grid_log_div]; norm_num


@[money_unfold] def grain (u : Param) (ρ : ℝ) :=
  u.ratio * (100 * (2 * u.h) * √√ρ)

include hm

lemma dist_mix [Nonempty ι] (hb : m.Splits b) {s : ι → TapeBits → Grid u.r}
    (hr : ∀ i, Balanced (r i)) (hs : ∀ i, Balanced (s i))
    {ρ : ℝ} (h : ∀ i, prob (fun w => r i w ≠ s i w) ≤ ρ) :
    dist (b.mix (fun i => m.f u (r i))) (b.mix (fun i => m.f u (s i))) ≤ grain u ρ := by
  simpa only [t.rate_cut, grid_log, Real.sqrt_one, mul_one, grain, Param.h, X] using hb.dist_mix_f_le u hm.tensor hr hs h

lemma splits (T : Tiles t.Reg ι)
    (hg : ∀ g i, Commute (t.act (Op.gate g)) (T.e i))
    (hs : ∀ {U}, t.Cheap U → t.Sp U → ∀ i, (T.e i).Stable U) :
    m.Splits T.blocks where
  fixed g i := by
    rw [hm.action,t.motion_apply,T.block]
    exact (Hom.Stable.range (hg g i)).map_eq (t.act_gate_bijective _).1
  fits_eval z r := (T.split _).mpr (hs (hm.cheap_eval z r) (hm.inv_eval z r))

namespace Canvas

lemma prism_splits : m.Splits c.prism.blocks :=
  splits hm _ c.gate_commute_prism (fun h => c.stable_prism h)

lemma mesh_splits (p : D.S ⟶ᵢ fixed ι) : m.Splits (c.mesh p).blocks :=
  splits hm _ (c.gate_commute_mesh p) (fun h => c.stable_mesh p h)


variable {x : TapeBits → Grid u.D} (hx : Orbit (bins_dvd u) x)

def pixel (m : Meter (F t.Cut)) (x : TapeBits → Grid u.D) (v : D.View) :=
  m.f u (bin (bins_dvd u) (D.lens v) x)

def image (m : Meter (F t.Cut)) (x : TapeBits → Grid u.D) :=
  c.prism.blocks.mix (pixel m x)

include hx

omit hm [t.Valid] in
lemma ch_pixel {I} (h : DependsOn x I) (v) : m.Ch I (pixel m x v) :=
  m.ch_f u (hx.bin_balanced _) (h.map (snap (bins_dvd u) ∘ project (D.lens v)))

lemma cheap_pixel (v r) : t.Cheap (cut (pixel m x v) r) :=
  hm.cheap_ch (ch_pixel hx (dependsOn_univ x) v) r

lemma inv_pixel (v r) : t.Sp (cut (pixel m x v) r) :=
  hm.inv_ch (ch_pixel hx (dependsOn_univ x) v) r

lemma law_image : displ 0 (c.image m x) = gaussianReal 0 2 :=
  law_mix (c.prism_splits hm) (fun v => hx.bin_balanced (D.lens v))

lemma size_image : size (c.image m x) ^ 2 = 2 := by
  have h := (c.prism_splits hm).size_mix_f_sq u (fun v => hx.bin_balanced (D.lens v))
  rw [grid_log_div,t.rate_cut,one_mul] at h
  exact h

lemma act_image (g : Gate) :
    m.act g (c.image m x) = c.image m (fun w => x (g⁻¹ w)) := by
  rw [image,image,(c.prism_splits hm).act_mix]
  exact congrArg _ (funext fun _ => m.act_f_eq u (hx.bin_balanced _) g)

lemma gate_image {I} (d : DependsOn x I) {g : Gate} (hg : g.On Iᶜ) (r) :
    t.Stable (Op.gate g) (cut (c.image m x) r) := by
  refine hm.stable_gate_of_act ?_ r
  rw [image,(c.prism_splits hm).act_mix]
  exact congrArg _ (funext fun v => (ch_pixel hx d v).fixed hg disjoint_compl_left)

omit hx hm in
lemma stable_image {a : t.Reg ⟶ₒ t.Reg} (h : ∀ v, Commute a (c.prism.e v)) {r}
    (s : ∀ v, a.Stable (cut (pixel m x v) r)) :
    a.Stable (cut (c.image m x) r) := by
  rw [image, Blocks.cut_mix]
  exact Hom.Stable.iSup fun v => (Hom.Stable.range (h v)).inf (s v)

lemma pure_image {f : D.script.R} (hf : f.Good D.n) (hp : f.Pure) (hz : f.cost D.n ≤ 0) (r) :
    t.Stable f (cut (c.image m x) r) :=
  c.stable_image (c.act_commute_prism hf hp hz) (fun v => inv_pixel hm hx v r hf hp)
lemma back_image (p r) : (c.back p).Stable (cut (c.image m x) r) :=
  c.stable_image (fun v => (c.commute_prism (c.retreat_rate p) v).symm)
    (fun v => c.stable_bracket (cheap_pixel hm hx v r) (inv_pixel hm hx v r) _)

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch
