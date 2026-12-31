module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StageMinimal
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Atlas
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.WaveTransfer

/-!
# Transfer between stages

Here is the single step of approximation that drives the real compression
limit. It handles finer grids, larger boxes **and** small linear coordinate
changes. We use the Atlas, with quantitative hypotheses `Gentle`. (Compare
`SmallWarp`, which had more liberal constants.)

Decompose the fine catalyst into coarse plus offset r, and the fine noise
into the coarse k, tile t and offset z. Actually compare after winding the
fine input by r. Now the fine signal, by fullness, reads exactly:

* the offset z, hot
* the coarse signal translated by t.

The fine thermal sees the coarse, tile, negative r and positive z in sum;
but z here can be dropped since there's a hot z. Thus the thermal is
close to coarse thermal with tile hot and r cold: use the levels comparison
with the atlas of **negative** offsets. Finally remove translation by t
with the hot t. This proves we have the probe's growth rule, up to error.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression
open EN Lab Canvas

variable {ι : Type} [Fintype ι] {ε : ℝ} {σ : V ι} {L : V ι ≃ₗ[ℝ] V ι} {b c : Box ι}

structure Gentle (σ : V ι) (L : V ι ≃ₗ[ℝ] V ι) (b : Box ι) (ε : ℝ) : Prop where
  pos : 0 ≤ ε
  small : ε ≤ 1
  source : b.Good ε
  near : NearId σ L (4 * ε)
  back : NearId σ L.symm (4 * ε)
  error x : ‖scaled σ (L (b.point σ x) - b.point σ x)‖ ≤ 8 * ε

lemma Gentle.refl (σ : V ι) (he : 0 ≤ ε) (he' : ε ≤ 1) (hb : b.Good ε) :
    Gentle σ (.refl ..) b ε :=
  ⟨he, he', hb, NearId.refl _ (by positivity), NearId.refl _ (by positivity), fun _ => by
    simpa using (show 0 ≤ 8 * ε by positivity)⟩

namespace Atlas
variable (a : Atlas σ L b c)

/-- Offsets chosen in the warped coarse mesh box. -/
def InCell : Prop := ∀ z, inside (b.mesh σ) (L.symm (a.r z))

def levels : Levels b c := ⟨a.Tile, a.Offset, a.pack.symm⟩

lemma tiny (gentle : Gentle σ L b ε) (h : a.InCell) (z) :
    ‖scaled σ (a.r z)‖ ≤ 8 * ε := by
  have h₁ := (h z).scaled_le a.pos gentle.pos (gentle.source.mesh_bound a.pos)
  have h₂ := gentle.near.upper (L.symm (a.r z))
  rw [LinearEquiv.apply_symm_apply] at h₂
  nlinarith [gentle.small, gentle.pos]

lemma levels_fine (gentle : Gentle σ L b ε) (tiny : ∀ z, ‖scaled σ (a.r z)‖ ≤ 8 * ε) :
    a.levels.IsFine ε where
  width i := Or.inr (by unfold Cell.w; linarith [(gentle.source i).1])
  info := by
    have ep := gentle.pos
    have := gentle.back.log_det_le a.pos (by positivity)
    rw [LinearEquiv.det_symm, map_inv, Units.val_inv_eq_inv_val, abs_inv, Real.log_inv] at this
    have : 0 < Nat.card b.Bin := Nat.card_pos
    have : 0 < Nat.card a.Tile := Nat.card_pos
    rw [a.bin_count, Real.log_mul (by positivity) (abs_ne_zero.mpr (Units.ne_zero _)),
      Real.log_mul (by positivity) (by positivity)]
    unfold levels
    linarith [show 0 ≤ (Nat.card ι : ℝ) * ε by positivity]
  position i := by
    refine ⟨fun t => a.t t i / σ i, ?_⟩
    intro x
    obtain ⟨⟨k, t, z⟩, rfl⟩ := a.pack.surjective x
    refine ⟨(L (b.point σ k)- b.point σ k) i / σ i + a.r z i / σ i,
      (abs_add_le ..).trans ((add_le_add ((scaled_abs_le σ _ i).trans (gentle.error _))
        ((scaled_abs_le σ _ i).trans (tiny _))).trans (by linarith)), ?_, ?_⟩
    · have hu : (b i).pitch ≤ ε :=
        (div_le_iff₀ (by positivity)).mpr (gentle.source i).2
      intro hlt
      linarith [gentle.pos]
    · unfold Levels.k Levels.t
      rw [show (a.levels.e) (a.pack (k, t, z)) = (k, t, z) from a.pack.symm_apply_apply _]
      convert (c i).at_scaled (a.pos i) _ (cong_net.mp (a.pack_spec (k, t, z)) i) using 1
      unfold point Cell.pt
      rw [←(b i).point_one_div (a.pos i)]
      simp only [Pi.sub_apply, Pi.add_apply]
      change b.point σ k i / σ i + _ + _ = _
      ring


end Atlas

variable {M : Lab finiteKit} {T w : ℝ} {H : Geo finiteKit} {I : Type*}

lemma Levels.state_tile [ReadingComparisonResults]
    (a : Levels b c) (g : Good H w) (ht : 0 ≤ T) (hp : 0 ≤ ε) (hs : ε ≤ 1) (hf : a.IsFine ε)
    {u : Option (Smooth ι M)} (hb : b.Supports u) (hc : c.Supports u)
    (k : I → b.Noise) (t : I → a.tile) (z : I → a.offset) (v : I → M) :
    Close (640 * dimCost ι * ε ^ (1 / 3:ℝ) * T * √w)
      (EN.tile (fun i => (a.e.symm (k i, t i, z i), v i)) (c.state H u T))
      (EN.tile t (anchor H a.tile T) * (EN.tile (fun i => (k i, v i)) (b.state H u T) *
        EN.tile z (0 : State H a.offset))) := by
  have h := close_tile (fun i => (a.e.symm (k i, t i, z i), v i)) (Levels.state g ht hp hs hf hb hc)
  rw [pad_app, tile_push] at h
  have he : ∀ i,
      (a.openGate M).symm.symm (a.e.symm (k i, t i, z i), v i) = (t i, (k i, v i), z i) := by
    intro i; change ((a.e _).2.1, ((a.e _).1, v i), (a.e _).2.2) = _
    rw [Gate.apply_symm_apply]
  simp only [he] at h
  exact h


variable {B B' : Type} [AddCommGroup B] [AddCommGroup B'] {e : B ≃+ B'}

omit [Fintype ι] in
lemma Transversal.push (L : V ι ≃ₗ[ℝ] V ι) (e : B ≃+ B')
    {K K' : ML ι B} {A : Type} {r : A → G ι B} (h : Transversal K K' r) :
    Transversal (K.push L e) (K'.push L e) (fun i => move L e (r i)) := by
  refine h.map (move L e).toAddMonoidHom (ML.push_mono _ _ h.le)
    (fun _ hx => (ML.move_mem_push ..).mpr hx) (fun _ _ => ML.move_mem_push ..) ?_
  intro y hy
  obtain ⟨x, rfl⟩ := (move L e).surjective y
  exact ⟨x, (ML.move_mem_push ..).mp hy, .refl _⟩

namespace Atlas

section Coordinates
variable (a : Atlas σ L b c) (e : B ≃+ B')

/-- Packed noise after winding. -/
def line (k : b.Noise) (t : a.Tile) (r z : a.Offset) : c.Noise :=
  a.pack (k, t, z) - c.loc a.pos (a.r r)

omit [Fintype ι] in
lemma offset_trans :
    Transversal ((grid (b.mesh σ) B).push L e) (grid (c.mesh σ) B') (fun z => (a.r z, 0)) := by
  convert a.offset_grid B' using 1
  ext x
  simp only [ML.mem_push, mem_grid_iff, move_fst]

omit [Fintype ι] in
def shift (B : Type) [AddCommGroup B] (t : a.Tile) : G ι B := (L.symm (a.t t), 0)

omit [Fintype ι] in
lemma shift_mem (t) : a.shift B t ∈ grid (b.mesh σ) B :=
  mem_grid_iff.mpr (a.t_mem t)

def bridge (k : b.Noise) (t : a.Tile) (r z : a.Offset) : G ι B' :=
  move L e (b.node σ k + a.shift B t) + (a.r z, 0) - (a.r r, 0)

omit [Fintype ι] in
lemma bridge_mem (k t r z) : a.bridge e k t r z ∈ grid (c.mesh σ) B' :=
  AddSubgroup.sub_mem _ (AddSubgroup.add_mem _
    ((a.offset_trans e).le ((ML.move_mem_push ..).mpr
      (AddSubgroup.add_mem _ (b.node_mem _ _) (a.shift_mem _)))) ((a.offset_trans e).mem _))
    ((a.offset_trans e).mem _)

lemma line_spec (k t r z) :
    Cong (net (c.side σ)) (c.point σ (a.line k t r z)) (a.bridge e k t r z).1 := by
  rw [line, pack_loc, sub_eq_add_neg, ←c.loc_neg a.pos (a.offsets.mem r),
      ←c.loc_add _ (a.trans_point.mem _) (neg_mem (a.offsets.mem r))]
  convert c.loc_spec a.pos (add_mem (a.trans_point.mem _) (neg_mem (a.offsets.mem r))) using 1
  simp [point, bridge, move_fst, Box.node, shift]; abel

end Coordinates

variable {D : ALab finiteKit} {s : Stage ι B} {f : Stage ι B'}
  {m : Msg ι B M} {J : Mark ι B D}
  (a : Atlas m.σ L s.b f.b) (hs : s.Base m J)
  (hf : f.Base (m.push L e) (J.push L e)) (full : f.Full m.σ)

omit [Fintype ι] in
def post (e : B ≃+ B') (p : s.a.C.lab.prod a.Offset) : G ι B' :=
  move L e (hs.model.rep p.1) + (a.r p.2, 0)

omit [Fintype ι] in
lemma post_trans (e : B ≃+ B') :
    Transversal (J.push L e).J0 (f.ground (m.push L e)) (a.post hs e) := by
  rw [Mark.push_J0]
  exact (hs.model.transversal.push L e).prod (a.offset_trans e)

/-- Packed fine catalyst. -/
def route : Gate (s.a.C.lab.prod a.Offset) f.a.C.lab :=
  hf.model.encode (a.post_trans hs e)

include full

private lemma sum_eq (u v k t r z) :
    a.route hs hf (u, r) + f.msgVal (m.push L e) v + f.nodeVal m.σ (a.line k t r z) =
      f.a.q (move L e (hs.model.rep u + m.m v + s.b.node m.σ k + a.shift B t) +
        (a.r z, 0)) := by
  have hh := a.bridge_mem e k t r z
  have hb := hf.node_eq full (mem_grid_iff.mp hh) (a.line_spec e k t r z)
  rw [show ((a.bridge e k t r z).1, (0:B')) = a.bridge e k t r z from Prod.ext rfl (by
    simp [bridge, Box.node, shift, move_snd])] at hb
  rw [route, hf.model.encode_apply, Stage.msgVal]
  have hp := (a.post_trans hs e).mem (u, r)
  erw [hb, ←hf.model.add _ hp _ (hf.mem _),
    ←hf.model.add _ (add_mem hp (hf.mem _)) _ hh]
  simp only [bridge, post, Msg.push, Function.comp_apply, map_add]
  apply congrArg
  abel

variable {x : State H D.lab}
  (hv : J.Valid) (cap : Caps D x 0 T)
  (u : I → s.a.C) (v : I → M) (k : I → s.b.Noise)
  (t : I → a.Tile) (r z : I → a.Offset)

include hv cap

private lemma signal [Control H] :
    tile (fun i =>
      a.route hs hf (u i, r i) + f.msgVal (m.push L e) (v i) +
        f.nodeVal m.σ (a.line (k i) (t i) (r i) (z i)))
      (f.a.signal (J.push L e) T x) =
    tile z (anchor H a.Offset T) *
      tile (fun i => u i + s.msgVal m (v i) + s.nodeVal m.σ (k i) + s.a.q (a.shift B (t i)))
        (s.a.signal J T x) := by
  simp only [a.sum_eq hs hf full]
  let p i := hs.model.rep (u i) + m.m (v i) + s.b.node m.σ (k i) + a.shift B (t i)
  have h₁ i := add_mem (hs.model.rep_mem (u i)) (hs.mem (v i))
  have h₂ i := add_mem (h₁ i) (s.b.node_mem _ (k i))
  have hp i : p i ∈ s.ground m := add_mem (h₂ i) (a.shift_mem _)
  have h i := (ML.move_mem_push _ L e _).mpr (hp i)
  have tr := a.offset_trans e
  have h' i := add_mem (tr.le (h i)) (tr.mem (z i))
  obtain ⟨d⟩ := hs.covers.display hv
  have hv' : (J.push L e).Valid := hv.push ..
  erw [←hf.model.glow hf.covers.le hv' cap h',
    glow_refine (ML.push_mono L e hs.covers.le) ⟨d.moveAlong ..⟩ (hf.covers.display hv') cap tr z h,
    glow_move L e ⟨d⟩ cap hp, hs.model.glow hs.covers.le hv cap hp]
  congr 2
  funext i
  unfold p
  rw [Function.comp_apply, hs.model.add _ (h₂ i) _ (a.shift_mem _),
    hs.model.add _ (h₁ i) _ (s.b.node_mem _ _),
    hs.model.add _ (hs.model.rep_mem _) _ (hs.mem _), hs.model.q_rep]
  rfl


omit full hv cap in
private lemma frame {N N' D' Z T R R2 S S' : Canvas H I} {c : ℝ}
    (sig : D' = Z * S') (h : T * S = T * S')
    (n : Z * N' = Z * R2) (r : Close c R2 (T * (N * R))) :
    Close c (D' * N') (S * N * R * (T * Z)) := by
  rw [sig, mul_comm Z S', mul_assoc, n]
  convert (r.mul_left Z).mul_left S' using 1
  calc
    _ = (T * S) * N * R * Z := by ac_rfl
    _ = _ := by rw [h]; ac_rfl

variable [ReadingComparisonResults]

/-- Canvas comparison with coordinates free. -/
lemma transfer (g : Good H w) (hw : Gentle m.σ L s.b ε) (hc : a.InCell) :
    Close (640 * dimCost ι * ε ^ (1 / 3:ℝ) * T * √w)
      (tile (fun i => ((a.route hs hf (u i, r i), a.line (k i) (t i) (r i) (z i)), v i))
        (f.input (m.push L e) (J.push L e) T x))
      (tile (fun i => ((u i, k i), v i)) (s.input m J T x) *
        tile r (0 : State H a.Offset) *
        (tile t (anchor H a.Tile T) * tile z (anchor H a.Offset T))) := by
  let := g.split
  let := g.control
  rw [hf.tile_input, hs.tile_input]
  have hl := a.neg.levels_fine hw (fun z => by simpa [Atlas.neg] using a.tiny hw hc z)
  refine frame (a.signal hs hf full hv cap u v k t r z) ?_ ?_
    (a.neg.levels.state_tile g cap.le hw.pos hw.small hl hs.supports hf.supports k t r v)
  · exact (hs.covers.caps_signal hv cap).high.tile_shift t
      ⟨fun j => s.a.q (a.shift B j), trivial⟩ (fun _ => rfl)
  · symm
    refine (f.b.high_state H m.smooth T).tile_shift z
      ⟨fun j => f.b.loc a.pos (a.r j), trivial⟩ (fun i => Prod.ext ?_ rfl)
    exact (a.pack_neg _ _ _ _).symm

include hs hf
lemma read {Z : Type} [MetricSpace Z] (p : Probe H T M Z)
    (g : Good H w) (hw : Gentle m.σ L s.b ε) (hc : a.InCell) :
    dist (p.read (f.input (m.push L e) (J.push L e) T x)) (p.read (s.input m J T x)) ≤
      640 * dimCost ι * ε ^ (1 / 3:ℝ) * T * √w := by
  let := g.split
  let := g.control
  let c := (a.route hs hf).symm
  let d := a.pack.symm
  rw [←hf.wound_read p full (hv.push ..) cap
    (fun u _ => f.b.loc a.pos (a.r (c u).2))]
  apply p.compare c d
  rw [Stage.tile_wound, anchor_prod, tile_tens]
  convert a.transfer hs hf full hv cap (fun i : f.label M => (c i.1.1).1) Prod.snd
    (fun i => (d i.1.2).1) (fun i => (d i.1.2).2.1) (fun i => (c i.1.1).2)
    (fun i => (d i.1.2).2.2) g hw hc using 2
  funext i
  simp [c, d, line]

end Atlas
variable [ReadingComparisonResults]

lemma tiling_read {Z : Type} [MetricSpace Z] (p : Probe H T M Z)
    {D : ALab finiteKit} {s : Stage ι B} {f : Stage ι B'}
    {m : Msg ι B M} {J : Mark ι B D} {x : State H D.lab}
    (g : Good H w) (hv : J.Valid) (cap : Caps D x 0 T)
    (hs : s.Valid m J)
    (hf : f.Base (m.push L e) (J.push L e)) (full : f.Full m.σ)
    (ht : Tiling m.σ L s.b f.b) (hw : Gentle m.σ L s.b ε) :
    dist (p.read (f.input (m.push L e) (J.push L e) T x)) (p.read (s.input m J T x)) ≤
      640 * dimCost ι * ε ^ (1 / 3:ℝ) * T * √w := by
  let := g.split
  let := g.control
  obtain ⟨b, hb⟩ := hs.exists_base
  rw [hs.remove_read p hb hv cap]
  obtain ⟨a, ha⟩ := ht.exists_atlas
  exact Atlas.read (s := ⟨b, s.b⟩) a hb hf full hv cap p g hw ha

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
