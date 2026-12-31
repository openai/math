module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Abundant

/-!
# Change of grid: geometry of a torus

A tiling atlas from coarse box b to finer c via L. Identify the noise group
of c with its grid modulo box sides. Tile this torus by images under L
of coarse torus points (with coarse mesh). Torus points then have three
coordinates: coarse point, tile, and offset (residue of the fine grid
modulo the warped coarse grid).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

variable {ι : Type}

/-- Tiling with choices of representatives. -/
structure Atlas (σ : V ι) (L : V ι ≃ₗ[ℝ] V ι) (b c : Box ι)
    extends Tiling σ L b c where
  Tile : Lab finiteKit
  Offset : Lab finiteKit
  t : Tile → V ι
  r : Offset → V ι
  tiles : Transversal (net (c.side σ)) (warp L (b.side σ)) t
  offsets : Transversal (warp L (b.mesh σ)) (net (c.mesh σ)) r

variable {σ : V ι} {L : V ι ≃ₗ[ℝ] V ι} {b c : Box ι}

namespace Box

variable (b : Box ι)

/-- Locate a grid point (only intended on the mesh). -/
def loc (h : Vpos σ) : V ι → b.Noise := (b.trans_point h).locate

lemma loc_spec (h : Vpos σ) {x} (hx : x ∈ net (b.mesh σ)) :
    Cong (net (b.side σ)) (b.point σ (b.loc h x)) x :=
  (b.trans_point h).spec hx

lemma loc_add (h : Vpos σ) {x y} (hx : x ∈ net (b.mesh σ)) (hy : y ∈ net (b.mesh σ)) :
    b.loc h (x+y) = b.loc h x + b.loc h y :=
  (b.trans_point h).inj (((b.loc_spec h ((net _).add_mem hx hy)).trans
    ((b.loc_spec h hx).add (b.loc_spec h hy)).symm).trans (b.point_add ..).symm)

@[simp] lemma loc_point (h : Vpos σ) (x : b.Noise) : b.loc h (b.point σ x) = x :=
  (b.trans_point h).inj (b.loc_spec h (b.point_mem σ x))

@[simp] lemma loc_zero (h : Vpos σ) : b.loc h 0 = 0 := by simpa using b.loc_point h 0

lemma loc_neg (h : Vpos σ) {x} (hx : x ∈ net (b.mesh σ)) :
    b.loc h (-x) = -b.loc h x :=
  eq_neg_of_add_eq_zero_left (by rw [← loc_add _ _ ((net _).neg_mem hx) hx]; simp)

lemma warp_trans (h : Vpos σ) (L : V ι ≃ₗ[ℝ] V ι) :
    Transversal (warp L (b.side σ)) (warp L (b.mesh σ)) (fun x => L (b.point σ x)) := by
  have ht := b.trans_point h
  apply ht.map L.toAddMonoidHom (warp_mono ht.le)
    (fun _ hx => apply_mem_warp.mpr hx) (fun _ _ => apply_mem_warp)
  intro y hy
  obtain ⟨x,rfl⟩ := L.surjective y
  exact ⟨x, apply_mem_warp.mp hy, Cong.refl _⟩

end Box

namespace Atlas

variable (a : Atlas σ L b c)

def neg : Atlas σ L b c where
  r z := -a.r z
  offsets := a.offsets.neg
  toTiling := a.toTiling
  Tile := a.Tile
  Offset := a.Offset
  t := a.t
  tiles := a.tiles

lemma t_mem (t) : a.t t ∈ warp L (b.mesh σ) :=
  (b.warp_trans a.pos L).le (a.tiles.mem t)

lemma offset_grid (B : Type) [AddCommGroup B] :
    Transversal ((grid (b.mesh σ) B).push L (.refl _)) (grid (c.mesh σ) B)
      (fun z => (a.r z,0)) := by
  apply a.offsets.map (AddMonoidHom.inl _ B) (grid_push_le (.refl B) a.mesh)
  · intro x hx; exact mem_grid_iff.mpr hx
  · intros; rw [ML.mem_push, mem_grid_iff]
    rfl
  · intro y hy
    refine ⟨y.1, mem_grid_iff.mp hy, Cong.of_mem ?_⟩
    rw [ML.mem_push, mem_grid_iff, move_fst, Prod.fst_sub, AddMonoidHom.inl_apply, sub_self, map_zero]
    exact AddSubgroup.zero_mem _

variable [Fintype ι]

abbrev XYZ := b.noise.lab.prod (a.Tile.prod a.Offset)

def point (x : a.XYZ) : V ι := (a.t x.2.1 + L (b.point σ x.1)) + a.r x.2.2

lemma trans_point :
    Transversal (net (c.side σ)) (net (c.mesh σ)) a.point :=
  ((a.tiles.prod (b.warp_trans a.pos L)).prod a.offsets).comp (Y := a.XYZ)
    ⟨fun x => ((x.2.1,x.1),x.2.2),fun y => (y.1.2,y.1.1,y.2),fun _ => rfl,fun _ => rfl⟩

/-- Pack torus coordinates, coarse-tile-offset. -/
def pack : a.XYZ.Gate c.noise.lab :=
  ⟨a.trans_point.equiv (c.trans_point a.pos), True.intro⟩

lemma pack_loc (x : a.XYZ) : a.pack x = c.loc a.pos (a.point x) := rfl

lemma pack_spec (x : a.XYZ) :
    Cong (net (c.side σ)) (c.point σ (a.pack x)) (a.point x) :=
  a.trans_point.equiv_spec _ _

lemma pack_neg (k t z r) :
    a.pack (k,t,z) - c.loc a.pos (a.r r) =
      a.neg.pack (k,t,r) + c.loc a.pos (a.r z) := by
  have he : a.t t + L (b.point σ k) ∈ net (c.mesh σ) :=
    a.mesh (AddSubgroup.add_mem _ (a.t_mem _) (apply_mem_warp.mpr (b.point_mem _ _)))
  have hz := a.offsets.mem z
  have hr := a.offsets.mem r
  rw [pack_loc, pack_loc]
  change c.loc a.pos (_ + a.r z) - _ = c.loc a.pos (a.t t + L (b.point σ k) + -a.r r) + _
  rw [c.loc_add _ he hz, c.loc_add _ he ((net _).neg_mem hr), c.loc_neg _ hr]
  abel

/-- Bin count comparison. -/
lemma bin_count :
    (Nat.card c.Bin : ℝ) =
      Nat.card a.Tile * Nat.card b.Bin * |(L.det : ℝ)| := by
  have := (hasVol_net (c.side_pos a.pos)).of_le (hasVol_warp _ (b.side_pos a.pos)) a.period
  rw [c.prod_side, b.prod_side, ← a.tiles.card] at this
  apply mul_right_cancel₀ (Finset.prod_pos (s := Finset.univ) (fun i _ => a.pos i)).ne'
  rw [this]
  ring

end Atlas

variable [Fintype ι]

lemma Tiling.exists_atlas (h : Tiling σ L b c) :
    ∃ a : Atlas σ L b c, ∀ z, inside (b.mesh σ) (L.symm (a.r z)) := by
  let X := Classes (net (c.side σ)) (warp L (b.side σ))
  let Y := Classes (warp L (b.mesh σ)) (net (c.mesh σ))
  have : Finite X := (Nat.card_pos_iff.mp
    ((hasVol_net (c.side_pos h.pos)).relIndex_pos (hasVol_warp _ (b.side_pos h.pos)) h.period)).2
  have : Finite Y := (Nat.card_pos_iff.mp
    ((hasVol_warp _ (b.mesh_pos h.pos)).relIndex_pos (hasVol_net (c.mesh_pos h.pos)) h.mesh)).2
  let r (y : Y) := y.rep - L (snapV (b.mesh σ) (L.symm y.rep))
  refine ⟨⟨h,.ofFinite X,.ofFinite Y, _, r, Classes.transversal h.period,
    (Classes.transversal h.mesh).congr ?_⟩, ?_⟩
  · intro y
    symm
    unfold r
    rw [Cong.iff, sub_sub_cancel]
    exact apply_mem_warp.mpr (snapV_mem _ _)

  · intro y
    change inside _ (L.symm (r y))
    unfold r
    rw [map_sub, LinearEquiv.symm_apply_apply]
    exact sub_snapV (b.mesh_pos h.pos) _

/-- Quantitative data for an accurate change of grid. -/
structure SmallWarp (σ : V ι) (L : V ι ≃ₗ[ℝ] V ι) (b c : Box ι) (ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1
  source : b.Good ε
  target : c.Good ε
  near : NearId σ L (16*ε)
  back : NearId σ L.symm (16*ε)
  local_error (x : b.Noise) :
    ‖scaled σ (L (b.point σ x) - b.point σ x)‖ ≤ 32*ε

structure Atlas.Small (a : Atlas σ L b c) (ε : ℝ) : Prop extends SmallWarp σ L b c ε where
  tiny (z : a.Offset) : ‖scaled σ (a.r z)‖ ≤ 32*ε

variable {ε : ℝ}

lemma SmallWarp.id (σ : V ι) (hp : 0 < ε) (hs : ε ≤ 1) (hb : b.Good ε) (hc : c.Good ε) :
    SmallWarp σ (.refl ..) b c ε :=
  ⟨hp,hs,hb,hc,NearId.refl _ (by positivity),NearId.refl _ (by positivity), fun _ => by
    simpa using (show 0 ≤ 32*ε by positivity)⟩

omit [Fintype ι] in
lemma Box.Good.mesh_bound (h : b.Good ε) (hp : Vpos σ) (i : ι) :
    b.mesh σ i ≤ ε * σ i := by
  apply (div_le_iff₀ (show 0 < ((b i).depth.val : ℝ) by positivity)).mpr
  linarith [mul_le_mul_of_nonneg_right (h i).2 (hp i).le]

lemma SmallWarp.smallAtlas (hw : SmallWarp σ L b c ε) {a : Atlas σ L b c}
    (h : ∀ z, inside (b.mesh σ) (L.symm (a.r z))) :
    a.Small ε where
  toSmallWarp := hw
  tiny z := by
    have h₁ := (h z).scaled_le a.pos hw.pos.le (hw.source.mesh_bound a.pos)
    have h₂ := hw.near.upper (L.symm (a.r z))
    rw [LinearEquiv.apply_symm_apply] at h₂
    nlinarith [hw.small,hw.pos]

lemma Tiling.smallAtlas (h : Tiling σ L b c) (hw : SmallWarp σ L b c ε) :
    ∃ a : Atlas σ L b c, a.Small ε :=
  let ⟨a,ha⟩ := h.exists_atlas
  ⟨a,hw.smallAtlas ha⟩

lemma Atlas.Small.neg {a : Atlas σ L b c} (h : a.Small ε) : a.neg.Small ε :=
  ⟨h.toSmallWarp, fun z => by simpa [Atlas.neg] using h.tiny z⟩

lemma SmallWarp.log_det (hw : SmallWarp σ L b c ε) (h : Vpos σ) :
    |Real.log (abs (L.det : ℝ))| ≤ Nat.card ι * (16*ε) := by
  have hx := hw.pos
  refine abs_le.mpr ⟨?_,hw.near.log_det_le h (by positivity)⟩
  have := hw.back.log_det_le h (by positivity)
  rw [LinearEquiv.det_symm, map_inv, Units.val_inv_eq_inv_val, abs_inv, Real.log_inv] at this
  linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
