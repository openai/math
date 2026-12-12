module
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Models
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost
public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Selection
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLimit
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Sector
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Holomorphic
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ

open Presentation Tensor Tensor.Flat PeriodRelations.Score Filter Topology

variable {X : Type}

structure Bin (l r : PortLayout) where
  dst : PortLayout
  inL : l.port → dst.port
  inR : r.port → dst.port
  injL : Function.Injective inL
  injR : Function.Injective inR
  localL : l.net.Local dst.net inL
  localR : r.net.Local dst.net inR
  y : ℝ
  tag : dst.port → Bool
  tagAt : dst.net.At y tag
  tagL (x) : tag (inL x) = false
  tagR (x) : tag (inR x) = true

namespace Bin

open Matrix

@[implicit_reducible] def std (l r : PortLayout) (y : ℝ) : Bin l r where
  dst := (l.prod r).prod (.atom y Bool)
  inL x := ((x, Classical.ofNonempty), false)
  inR x := ((Classical.ofNonempty, x), true)
  injL _ _ h := congrArg Prod.fst (congrArg Prod.fst h)
  injR _ _ h := congrArg Prod.snd (congrArg Prod.fst h)
  localL _ _ _ h := ⟨⟨h, by rfl⟩, fun _ => rfl⟩
  localR _ _ _ h := ⟨⟨by rfl, h⟩, fun _ => rfl⟩
  y := y
  tag := Prod.snd
  tagAt _ _ h := h.2 rfl
  tagL _ := rfl
  tagR _ := rfl

@[implicit_reducible] def trim (l : PortLayout) (y : ℝ) : Bin l l where
  dst := l.prod (.atom y Bool)
  inL x := (x, false)
  inR x := (x, true)
  injL _ _ h := congrArg Prod.fst h
  injR _ _ h := congrArg Prod.fst h
  localL _ _ _ h := ⟨h, fun _ => rfl⟩
  localR _ _ _ h := ⟨h, fun _ => rfl⟩
  y := y
  tag := Prod.snd
  tagAt _ _ h := h.2 rfl
  tagL _ := rfl
  tagR _ := rfl

lemma rad_std (l r : PortLayout) (y : ℝ) :
    (std l r y).dst.rad ≤ max (max l.rad r.rad) |y| :=
  (PortLayout.rad_prod_le ..).trans (max_le_max (PortLayout.rad_prod_le ..) (PortLayout.rad_atom_le ..))

lemma rad_trim (l : PortLayout) (y : ℝ) :
    (trim l y).dst.rad ≤ max l.rad |y| :=
  (PortLayout.rad_prod_le ..).trans (max_le_max le_rfl (PortLayout.rad_atom_le ..))

section

variable {l r : PortLayout} (b : Bin l r)

lemma cost_inL (t : ℝ) : Cost t b.dst l (probe b.inL) 0 :=
  Cost.probe t b.injL b.localL

lemma cost_inR (t : ℝ) : Cost t b.dst r (probe b.inR) 0 :=
  Cost.probe t b.injR b.localR

def ports : l.port ⊕ r.port → b.dst.port := Sum.elim b.inL b.inR

lemma inL_ne_inR (i j) : b.inL i ≠ b.inR j := by
  intro h
  simpa [tagL, tagR] using congrArg b.tag h

lemma ports_injective : Function.Injective b.ports := by
  rintro (i|i) (j|j) h
  · exact congrArg _ (b.injL h)
  · exact (b.inL_ne_inR i j h).elim
  · exact (b.inL_ne_inR j i h.symm).elim
  · exact congrArg _ (b.injR h)

variable (A : Matrix X l.port ℂ) (B : Matrix X r.port ℂ)

def fill : Matrix X b.dst.port ℂ := A * probe b.inL + B * probe b.inR

lemma fill_inL (x : X) (i) : b.fill A B x (b.inL i) = A x i := by
  classical
  simp [fill, mul_apply, probe_apply, b.injL.eq_iff, Ne.symm (b.inL_ne_inR _ _)]

lemma fill_inR (x : X) (i) : b.fill A B x (b.inR i) = B x i := by
  classical
  simp [fill, mul_apply, probe_apply, b.injR.eq_iff, b.inL_ne_inR]

lemma fill_void (x : X) {i} (hi : i ∉ Set.range b.ports) : b.fill A B x i = 0 := by
  classical
  have hl (j) : b.inL j ≠ i := fun h => hi ⟨.inl j, h⟩
  have hr (j) : b.inR j ≠ i := fun h => hi ⟨.inr j, h⟩
  simp [fill, mul_apply, probe_apply, hl, hr]

lemma mul_inL : b.fill A B * (probe b.inL)ᵀ = A := by
  rw [mul_probe]
  exact Matrix.ext (b.fill_inL A B)

lemma mul_inR : b.fill A B * (probe b.inR)ᵀ = B := by
  rw [mul_probe]
  exact Matrix.ext (b.fill_inR A B)

end

variable (p q : Tile X) (b : Bin p.gen.portLayout q.gen.portLayout) (s t : ℝ)

@[implicit_reducible] def gen : Gen X where
  portLayout := b.dst
  mat := b.fill p.gen.mat q.gen.mat
  surj v := by
    obtain ⟨u,hu⟩ := p.gen.surj v
    exact ⟨(probe b.inL)ᵀ *ᵥ u, by rw [mulVec_mulVec, mul_inL]; exact hu⟩

def score (i : b.dst.port) : ℝ :=
  bif b.tag i then q.pay + -s else p.pay

@[implicit_reducible] def thaw : Gen X :=
  (b.gen p q).thaw t (b.score p q s)

lemma thaw_fill :
    (b.thaw p q s t).mat =
      b.fill (p.player t).mat ((q.shift (-s)).player t).mat := by
  ext x i
  change (Real.exp (b.score p q s i / t) : ℂ) * b.fill p.gen.mat q.gen.mat x i = _
  by_cases hi : i ∈ Set.range b.ports
  · rcases hi with ⟨(i|i), rfl⟩
    · rw [show b.ports (.inl i) = b.inL i from rfl, fill_inL, fill_inL, score, tagL]; rfl
    · rw [show b.ports (.inr i) = b.inR i from rfl, fill_inR, fill_inR, score, tagR]; rfl
  rw [b.fill_void _ _ x hi, b.fill_void _ _ x hi, mul_zero]

lemma thaw_mat :
    (b.thaw p q s t).mat =
      (show Matrix X p.gen.portLayout.port ℂ from (p.player t).mat) * probe b.inL +
        (show Matrix X q.gen.portLayout.port ℂ from ((q.shift (-s)).player t).mat) * probe b.inR :=
  b.thaw_fill p q s t

lemma thaw_mul_inL :
    (show Matrix X b.dst.port ℂ from (b.thaw p q s t).mat) * (probe b.inL)ᵀ =
      (p.player t).mat := by
  rw [thaw_fill, mul_inL]

lemma thaw_mul_inR :
    (show Matrix X b.dst.port ℂ from (b.thaw p q s t).mat) * (probe b.inR)ᵀ =
      ((q.shift (-s)).player t).mat := by
  rw [thaw_fill, mul_inR]

lemma isScore : IsScore b.dst.net (b.score p q s) :=
  (IsScore.atom b.y (fun a => bif a then q.pay + -s else p.pay)).pull b.tagAt.local_atom

lemma firm (hp : p.Uniform) (hq : q.Uniform) : (b.gen p q).Firm := by
  intro σ
  obtain ⟨zl,hl,el⟩ := hp σ
  obtain ⟨zr,hr,er⟩ := hq σ
  let d (a : Bool) := bif a then zr else zl
  refine ⟨_, (b.tagAt.then_apply d).pure,
    fun j => by cases b.tag j; exact hl; exact hr, ?_⟩
  intro x j
  change σ (b.fill _ _ x j) = _ * b.fill _ _ x j
  by_cases hj : j ∈ Set.range b.ports
  · rcases hj with ⟨(i|i), rfl⟩
    · simpa [d, ports, fill_inL, tagL] using el x i
    · simpa [d, ports, fill_inR, tagR] using er x i
  simp [b.fill_void _ _ x hj]

variable [Fintype X]

lemma eu_sq :
    ThermalPrice.eu (ThermalPrice.vec (b.gen p q).mat) ^ 2 =
      ThermalPrice.eu (ThermalPrice.vec p.gen.mat) ^ 2 + ThermalPrice.eu (ThermalPrice.vec q.gen.mat) ^ 2 := by
  simp only [ThermalPrice.eu_sq, ThermalPrice.vec, Fintype.sum_prod_type, ← Finset.sum_add_distrib, gen]
  refine Finset.sum_congr rfl fun x _ => ?_
  let g i := ‖b.fill p.gen.mat q.gen.mat x i‖ ^ 2
  refine ((Fintype.sum_of_injective _ b.ports_injective
    (fun i => g (b.ports i)) g (by
      intro i hi; simp [g, b.fill_void _ _ x hi]) (fun _ => rfl)).symm).trans ?_
  simp [Fintype.sum_sum_type, g, ports, fill_inL, fill_inR]

def ice (v : Profile) (side : Side) : ℝ :=
  (b.gen p q).coldVolume v side (b.score p q s)

def heat (c : VolumeData) : ℝ :=
  (b.thaw p q s c.t).vol c

variable {v : Profile}

lemma snow_heat (n : ColdLimit v) (hp : p.Uniform) (hq : q.Uniform) (side : Side) :
    Tendsto (fun i => b.heat p q s ⟨_, n.price i, side⟩)
      n.U (𝓝 (b.ice p q s v side)) :=
  n.vol _ (b.firm p q hp hq) (b.isScore p q s) side

lemma heat_le [Nonempty X] (hv : v.Tight)
    (hp : p.Gem) (hq : q.Gem) {t} (a : Places.Sample v t) (side : Side) :
    b.heat p q s ⟨_, a.P, side⟩ ≤ b.ice p q s v side + t * Real.log 2 := by
  apply ((b.firm p q hp.uniform hq.uniform).vol_le hv (b.isScore p q s) a side).trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ a.P.tpos.le)
  have : ThermalPrice.eu (ThermalPrice.vec (b.gen p q).mat) ^ 2 = 2 * Fintype.card X := by
    rw [eu_sq, hp.eu, hq.eu, two_mul]
  have h := congrArg Real.log this
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at h
  norm_num at h
  linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]

end Bin

namespace Tile

abbrev box (p q : Tile X) (y : ℝ) : Bin p.gen.portLayout q.gen.portLayout :=
  .std _ _ y

def ice [Fintype X] (p q : Tile X) (y s : ℝ) (v : Profile) (side : Side) : ℝ :=
  (p.box q y).ice p q s v side

def heat [Fintype X] (p q : Tile X) (y s : ℝ) (c : VolumeData) : ℝ :=
  (p.box q y).heat p q s c

end Tile

namespace Patch

variable (p q : Patch X) (y s : Legs)

private abbrev Port := (p.port × q.port) × Bool

private def map : Layout (Option Legs) (X × Port p q) :=
  (.prod (.atom none _) (((p.net.prod q.net).prod (.atom y Bool)).map some))

private def score (t : ℝ) (j : X × Port p q) : ℝ :=
  bif j.2.2 then mix t q.pay + -(mix t s) else mix t p.pay

private lemma isScore (t : ℝ) : IsScore (map p q y) (score p q s t) := by
  have h : (map p q y).At (some y) (fun j => j.2.2) := fun _ _ h => (h.2 y rfl).2 rfl
  exact (IsScore.atom (some y)
    (fun a => bif a then mix t q.pay + -(mix t s) else mix t p.pay)).pull h.local_atom

private def pos (z : Plane) (t : ℝ) : Option Legs → Plane :=
  Option.elim' z (wall ∘ mix t)

private abbrev bin (t : ℝ) := (p.tile t).box (q.tile t) (mix t y)

private lemma map_pos (z : Plane) (t : ℝ) :
    (map p q y).map (pos z t) = (bin p q y t).dst.scene z X := by
  unfold map
  change _ = (Layout.prod (.atom z X)
    ((((p.net.map (mix t)).prod (q.net.map (mix t))).prod (.atom (mix t y) Bool)).map wall))
  simp only [Layout.map_prod, Layout.map_atom, ← Layout.map_comp]
  rfl

private def entry : X × Port p q → ℂ :=
  ThermalPrice.vec ((bin p q 0 0).gen (p.tile 0) (q.tile 0)).mat

variable [Fintype X] [Nonempty X] {v : Profile}

private lemma fee_limit (hv : v.Tight) (side : Side) (t : ℝ) :
    Tendsto (fun h =>
      fee v ((map p q y).map (pos (side.hub h) t)) (entry p q) (score p q s t) -
        h * Real.log (Fintype.card X))
      atTop (𝓝 ((p.tile t).ice (q.tile t) (mix t y) (mix t s) v side)) := by
  simp only [map_pos]
  exact ((bin p q y t).gen (p.tile t) (q.tile t)).tendsto_coldVolume hv
    ((bin p q y t).isScore (p.tile t) (q.tile t) (mix t s)) side

theorem ice_tile (hv : v.Tight) (hc : Conic v) (side : Side)
    {t} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (p.tile t).ice (q.tile t) (mix t y) (mix t s) v side ≤
      (1-t) * (p.tile 0).ice (q.tile 0) (mix 0 y) (mix 0 s) v side +
        t * (p.tile 1).ice (q.tile 1) (mix 1 y) (mix 1 s) v side := by
  have H := fee_limit p q y s hv side
  refine le_of_tendsto_of_tendsto' (H t) (((H 0).const_mul _).add ((H 1).const_mul _)) fun h => ?_
  have hpos (z : Plane) : (fun j => (1-t) • pos z 0 j + t • pos z 1 j) = pos z t := by
    funext j
    cases j <;> ext k <;> fin_cases k <;> simp [pos, mix] <;> ring
  have hs : (fun j => (1-t) * score p q s 0 j + t * score p q s 1 j) = score p q s t := by
    ext j
    unfold score
    cases j.2.2 <;> simp [mix]
    ring
  have hfee := hc.fee_joint (isScore p q y s 0) (isScore p q y s 1)
    (entry p q) (pos (side.hub h) 0) (pos (side.hub h) 1) (sub_nonneg.mpr ht.2) ht.1
  rw [hpos, hs] at hfee
  linear_combination hfee

end Patch

namespace Tile

/-- Add a vertical translation at fixed generator data. -/
@[implicit_reducible] def slide (p : Tile X) (k : ℝ) : Tile X where
  gen := { p.gen with portLayout := { p.gen.portLayout with net := p.gen.portLayout.net.map (k + ·) } }
  pay := p.pay

variable (p q : Tile X) (k y s : ℝ)

lemma slide_signed [Fintype X] [Nonempty X] (c : Config X) (a b : ℝ) :
    (signed c a b).slide k = signed c (k+a) (k+b) := by
  have h (a b) : (curtain X a b).slide k = curtain X (k+a) (k+b) := by
    simp [curtain, slide, showGen, PortLayout.prod, PortLayout.atom, Layout.map_prod, Layout.map_atom]
  unfold signed
  simp only [add_le_add_iff_left]
  split
  · exact h ..
  · rw [← h]; rfl

private abbrev shifted := (p.slide k).box (q.slide k) (k + y)

private lemma slide_scene (side : Side) (h : ℝ) :
    ((p.box q y).dst.scene (side.hub h) X).map (wall k + ·) =
      (shifted p q k y).dst.scene (loc (side.sign * h) k) X := by
  have hw (a) : wall k + wall a = wall (k + a) := by ext i; fin_cases i <;> simp
  have hl : wall k + side.hub h = loc (side.sign * h) k := by ext i; fin_cases i <;> simp
  simp [PortLayout.scene, PortLayout.bank, Bin.std, PortLayout.prod, PortLayout.atom, slide,
    Layout.map_prod, Layout.map_atom, ← Layout.map_comp, hl, hw, Function.comp_def]

variable [Fintype X] [Nonempty X] {v : Profile}

theorem heat_slide {μ : Places.Law} {t} (β : Places.JointMean μ v t)
    (a : Places.Sample v t) (side : Side) :
    (p.slide k).heat (q.slide k) (k + y) s ⟨t, a.P, side⟩ =
      p.heat q y s ⟨t, (β.slide (wall k) a).P, side⟩ := by
  unfold heat Bin.heat
  apply tendsto_nhds_unique _ (Gen.tends_fee ..)
  apply (Gen.tends_offset _ _ k).congr
  intro h
  rw [Gen.fee_eq, Gen.offset]
  unfold ThermalPrice.Thermal.log
  -- translated price evaluates the translated scene, including the hub
  change _ = Real.log ((β.slide (wall k) a).P.ρ
    ((p.box q y).dst.scene (side.hub h) X) _) - _
  rw [β.slide_ρ, slide_scene]
  rfl

private lemma offset_unique (side : Side) (f : Plane → ℝ) (d : ℝ)
    (hf : ∀ z w, f z ≤ dist z w * d + f w) {l r : ℝ}
    (hl : Tendsto (fun h => f (side.hub h) - h*d) atTop (𝓝 l))
    (hr : Tendsto (fun h => f (loc (side.sign*h) k) - h*d) atTop (𝓝 r)) :
    l = r := by
  have h2 : Tendsto (fun h : ℝ => 2*h) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have h0 := (side.tends_hub_wall k).mul_const d
  apply le_antisymm
  · rw [← add_zero r, ← zero_mul d]
    refine le_of_tendsto_of_tendsto' (hl.comp h2) (hr.add h0) ?_
    intro h
    simp only [Function.comp_apply]
    have e : dist (side.hub (2*h)) (loc (side.sign*h) k) = dist (side.hub h) (wall k) := by
      rw [Side.dist_hub_loc, Side.dist_hub_wall]
      ring_nf
    linear_combination hf (side.hub (2*h)) (loc (side.sign*h) k) + d*e
  · rw [← add_zero l, ← zero_mul d]
    refine le_of_tendsto_of_tendsto' (hr.comp h2) (hl.add h0) ?_
    intro h
    simp only [Function.comp_apply]
    have e : dist (loc (side.sign*(2*h)) k) (side.hub h) = dist (side.hub h) (wall k) := by
      rw [dist_comm, Side.dist_hub_loc, Side.dist_hub_wall]
      ring_nf
    linear_combination hf (loc (side.sign*(2*h)) k) (side.hub h) + d*e

private lemma lip (hv : v.Tight) (g : Gen X) {sc} (hs : IsScore g.portLayout.net sc) (z w : Plane) :
    fee v (g.portLayout.scene z X) (ThermalPrice.vec g.mat) (fun j => sc j.2) ≤
      dist z w * Real.log (Fintype.card X) +
        fee v (g.portLayout.scene w X) (ThermalPrice.vec g.mat) (fun j => sc j.2) := by
  classical
  rw [← hv, ← fee_one]
  nth_rw 1 [← Matrix.one_mul g.mat]
  exact fee_mat v (IsScore.zero _) (g.portLayout.score_scene hs w X)
    (by rw [Matrix.one_mul]; exact fun e => g.vec_ne (by rw [e]; rfl)) (fun _ _ _ _ _ => by simp)

theorem ice_slide (hv : v.Tight) (hc : Conic v) (side : Side) :
    (p.slide k).ice (q.slide k) (k + y) s v side =
      p.ice q y s v side := by
  have h := (shifted p q k y).isScore _ _ s
  refine offset_unique k side _
    _ (lip hv ((shifted p q k y).gen _ _) h) (Gen.tendsto_coldVolume _ hv h side) ?_
  refine (((p.box q y).gen _ _).tendsto_coldVolume hv ((p.box q y).isScore p q s) side).congr fun h => ?_
  have he := hc.fee_translate
    ((p.box q y).dst.score_scene ((p.box q y).isScore p q s) (side.hub h) X)
    (ThermalPrice.vec ((p.box q y).gen p q).mat) id (wall k)
  rw [Layout.map_id, show (fun z => id z + wall k) = _ from funext fun z => add_comm z (wall k),
    slide_scene] at he
  exact congrArg (· - _) he.symm

end Tile

/-! ## Gem certification

In particular, signed curtains are gems: a Walsh wing acquires at most
a unit sign under conjugation, and the shared-label structure computes
the fee exactly.
-/

namespace Tile

open ThermalPrice
open Matrix hiding vec

variable {Y : Type} {p : Tile X} {q : Tile Y}

lemma Uniform.rows (hp : p.Uniform) (e : Y ≃ X) : (p.rows e).Uniform := by
  intro σ
  obtain ⟨z,hz,hm⟩ := hp σ
  exact ⟨z,hz, fun x i => hm _ i⟩

lemma Uniform.prod (hp : p.Uniform) (hq : q.Uniform) : (p.prod q).Uniform := by
  intro σ
  obtain ⟨z,hz,f⟩ := hp σ
  obtain ⟨w,hw,g⟩ := hq σ
  refine ⟨z*w, by simp [hz, hw], ?_⟩
  rintro ⟨x,y⟩ ⟨i,j⟩
  change σ (p.gen.mat x i * q.gen.mat y j) = _ * (_ * _)
  rw [map_mul, f, g, mul_mul_mul_comm]

variable [Fintype X]

private lemma walsh_uniform (c : Config X) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x y, σ (c.walsh x y) = z * c.walsh x y := by
  let d : ℂ := Real.sqrt (Fintype.card X)
  have hd : d ^ 2 = Fintype.card X := by
    unfold d
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (Fintype.card X))
  have hs : (σ d)^2 = d^2 := by rw [← map_pow, hd, map_natCast]
  change ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x y, σ (c.phase x y / d) = z * (c.phase x y / d)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · refine ⟨1, by simp, fun x y => ?_⟩
    rcases c.phase_sign x y with e | e <;> simp [e, h]
  · refine ⟨-1, by simp, fun x y => ?_⟩
    rcases c.phase_sign x y with e | e <;> simp [e, h, div_eq_mul_inv]

lemma Uniform.wing (hp : p.Uniform) (c : Config X) : (p.wing c).Uniform := by
  intro σ
  obtain ⟨z,hz,f⟩ := walsh_uniform c σ
  obtain ⟨w,hw,g⟩ := hp σ
  refine ⟨z*w, by simp [hz, hw], fun x i => ?_⟩
  change σ ((c.walsh * p.gen.mat) x i) = _ * ((c.walsh * p.gen.mat) x i)
  rw [mul_apply, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_mul, f, g, mul_mul_mul_comm]

lemma Gem.rows [Fintype Y] (hp : p.Gem) (e : Y ≃ X) : (p.rows e).Gem where
  uniform := hp.uniform.rows e
  eu := by
    rw [Fintype.card_congr e, ← hp.eu, ← eu_comp_equiv (vec p.gen.mat) (e.prodCongr (.refl _))]
    rfl
  vol b := by
    change (p.gen.rows _ e.injective).vol b + p.pay = 0
    rw [Gen.vol_reindex, hp.vol]

lemma Gem.prod [Fintype Y] [Nonempty X] [Nonempty Y]
    (hp : p.Gem) (hq : q.Gem) : (p.prod q).Gem where
  uniform := hp.uniform.prod hq.uniform
  eu := by
    have h := (eu_comp_equiv (tmul (vec p.gen.mat) (vec q.gen.mat))
      (Equiv.prodProdProdComm ..)).trans (eu_tmul ..)
    rw [Fintype.card_prod, Nat.cast_mul, ← hp.eu, ← hq.eu, ← mul_pow, ← h]
    rfl
  vol b := by
    change (p.gen.prod q.gen).vol b + (p.pay + q.pay) = 0
    rw [Gen.vol_prod, add_add_add_comm, hp.vol, hq.vol, add_zero]

lemma fee_wing (p : Tile X) (c : Config X) (b : VolumeData) (h : ℝ) :
    (p.wing c).gen.fee b h = p.gen.fee b h := by
  classical
  exact Gen.fee_of_unitary _ (p.wing c).gen.surj p.gen.surj
    (U := c.walsh) (by simp) rfl b h

open scoped Kronecker in
lemma Gem.wing (hp : p.Gem) (c : Config X) : (p.wing c).Gem where
  uniform := hp.uniform.wing c
  eu := by
    classical
    let D := p.gen.portLayout.port
    have hop : Op c.walsh 1 := (op_iff ..).mpr c.walsh_norm_le
    have h (A : Matrix X D ℂ) : ThermalPrice.eu (vec (c.walsh * A)) ≤ ThermalPrice.eu (vec A) := by
      have e : vec (c.walsh * A) = (c.walsh ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ vec A := by
        ext ⟨x,d⟩
        rw [kronecker_one_mulVec]; rfl
      rw [e]
      simpa using hop.kronecker_one.2 (vec A)
    have hb := h (c.walsh * p.gen.mat)
    rw [← Matrix.mul_assoc, c.walsh_mul, Matrix.one_mul] at hb
    change ThermalPrice.eu (vec (c.walsh * p.gen.mat)) ^ 2 = _
    rw [le_antisymm (h _) hb, hp.eu]
  vol b := by
    have h : (p.wing c).gen.vol b = p.gen.vol b :=
      iInf_congr (p.fee_wing c b)
    rw [h]; exact hp.vol _

variable [Nonempty X]

lemma gem_wire (y : ℝ) : (wire X y).Gem where
  uniform := by
    classical
    intro σ
    exact ⟨1, by simp, fun _ _ => by simp [wire, Gen.wire_mat, one_apply]⟩
  eu := by
    classical
    rw [eu_sq, Fintype.sum_prod_type]
    simp [wire, vec, Gen.wire_mat, one_apply,
      apply_ite (‖·‖), ite_pow]
  vol b := by simp [wire, Gen.vol_wire]

private lemma curtain_tagged (a b : ℝ) :
    (curtain X a b).gen.Tagged {a,b}
      (fun x => ((Equiv.sigmaUnique X (fun _ => Unit)).symm x).1) where
  nonempty := by simp
  supp := by
    intro y hy
    rcases Layout.supp_prod _ _ hy with h | h
    · have : y = a := Layout.supp_atom _ _ h
      simp [this]
    · have : y = b := Layout.supp_atom _ _ h
      simp [this]
  sep := by
    classical
    intro y hy x x' p q h hp hq
    simp [curtain_mat] at hp hq
    subst p; subst q
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with e|e
    · exact h.1 e
    · exact h.2 e

private lemma curtain_slice (a b : ℝ) (x : X) (c : VolumeData) (h : ℝ) :
    ((curtain X a b).gen.slice (Equiv.sigmaUnique X (fun _ => Unit)) x).face c h = 1 := by
  classical
  rw [Gen.face_eq]
  have he : vec ((curtain X a b).gen.slice (Equiv.sigmaUnique X (fun _ => Unit)) x).mat =
      Pi.single ((),(x,x)) 1 := by
    ext ⟨_,p⟩
    rw [Pi.single_apply]
    change (curtain X a b).gen.mat x p = _
    simp [curtain_mat]
  rw [he, Thermal.single]
  simp

lemma fee_curtain {a b : ℝ} (hab : a ≤ b) (c : VolumeData) (h : ℝ) :
    (curtain X a b).gen.fee c h + (curtain X a b).pay =
      ((dist (c.hub h) (wall a) + dist (c.hub h) (wall b)) / 2 - h) *
        Real.log (Fintype.card X) := by
  have e := (curtain_tagged (X := X) a b).face c h
  simp only [curtain_slice, Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_one] at e
  have he := congrArg Real.log e
  have hp := c.band_pos (s := {a,b}) (by simp) h
  rw [Real.log_rpow (Gen.face_pos ..), inv_mul_eq_iff_eq_mul₀ hp.ne',
    VolumeData.band, Finset.image_insert, Finset.image_singleton, Cap.width_triangle, perim3,
    dist_wall, abs_of_nonpos (sub_nonpos.mpr hab),
    dist_comm (wall b) (c.hub h)] at he
  rw [Gen.fee, he, show (curtain X a b).pay = -((b-a)/2 * Real.log (Fintype.card X)) from rfl]
  ring

lemma fee_signed (d : Config X) (a b : ℝ) (c : VolumeData) (h : ℝ) :
    (signed d a b).gen.fee c h + (signed d a b).pay =
      ((dist (c.hub h) (wall a) + dist (c.hub h) (wall b)) / 2 - h) *
        Real.log (Fintype.card X) := by
  unfold signed
  split
  · exact fee_curtain ‹_› c h
  · rw [fee_wing, add_comm (dist ..)]
    exact fee_curtain (le_of_not_ge ‹_›) c h

lemma gem_curtain {a b : ℝ} (hab : a ≤ b) : (curtain X a b).Gem where
  uniform := by
    classical
    intro σ
    exact ⟨1, by simp, fun _ _ => by simp [curtain_mat]⟩
  eu := by
    classical
    rw [eu_sq, Fintype.sum_prod_type]
    have he (x : X) :
        ∑ i, ‖(curtain X a b).gen.mat x i‖ ^ 2 = 1 := by
      erw [Fintype.sum_eq_single (x,x)]
      · simp [curtain_mat]
      · intro i hi; simp [curtain_mat, hi]
    simp [vec, he]
  vol c := by
    apply tendsto_nhds_unique ((Gen.tends_fee ..).add_const _)
    have H := (((c.side.tends_hub_wall a).add (c.side.tends_hub_wall b)).div_const 2).mul_const
      (Real.log (Fintype.card X))
    rw [add_zero, zero_div, zero_mul] at H
    apply H.congr
    intro h
    rw [fee_curtain hab, VolumeData.hub]
    ring

lemma gem_signed (d : Config X) (a b : ℝ) : (signed d a b).Gem := by
  unfold signed
  split
  · exact gem_curtain ‹_›
  · exact (gem_curtain (le_of_not_ge ‹_›)).wing _

end Tile

end OAI.NumberTheory.Transcendence.Schanuel.GHZ
