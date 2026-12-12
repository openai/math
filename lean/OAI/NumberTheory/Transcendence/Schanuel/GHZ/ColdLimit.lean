module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.SwitchBound

/-!
# The cold model

This is an iterated ultrafilter: first take temperature to zero
at each fixed pace index. All phase-stable objects with a known
exact cold volume can be compared using switches.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open Tensor Tensor.Flat PeriodRelations.Score ShiftedLattice

variable {ι : Type} {v : Profile}

/-- Cold hypotheses and inner net. -/
structure ColdLimit (v : Profile) where
  snow : PeriodRelations.Score.ColdLimit v
  tight : v.Tight
  conic : Conic v
  paint : RotationTree v

namespace ColdLimit
variable (g : ColdLimit v) (s : Season ι)

def U : Ultrafilter (ι × g.snow.ι) :=
  s.U.bind fun i => g.snow.U.map (Prod.mk i)

lemma eventually_iff {p : ι × g.snow.ι → Prop} :
    (∀ᶠ j in g.U s, p j) ↔ ∀ᶠ i in s.U, ∀ᶠ k in g.snow.U, p (i,k) := .rfl

lemma tendsto_fst : Tendsto (Prod.fst : ι × g.snow.ι → ι) (g.U s) s.U :=
  fun _ h => (g.eventually_iff s).mpr (Eventually.mono h fun _ hi => .of_forall fun _ => hi)

/-- Patch exceptionally hot inner indices. -/
lemma fits (i : ι) : ∃ k, g.snow.t k ≤ s.eps i :=
  (g.snow.zero.eventually (ge_mem_nhds (s.eps_pos i))).exists

def atIndex (i : ι) (k : g.snow.ι) : g.snow.ι :=
  if g.snow.t k ≤ s.eps i then k else (g.fits s i).choose

lemma eventually_at (i : ι) : ∀ᶠ k in g.snow.U, g.atIndex s i k = k :=
  (g.snow.zero.eventually (ge_mem_nhds (s.eps_pos i))).mono fun _ h => ite_eq_left h

lemma tends_at (i : ι) : Tendsto (g.atIndex s i) g.snow.U g.snow.U :=
  tendsto_id.congr' ((g.eventually_at s i).mono fun _ h => h.symm)

@[implicit_reducible] def model : Model s where
  κ := ι × g.snow.ι
  W := {
    U := g.U s
    eps j := s.eps j.1
    eps_pos _ := s.eps_pos _
    eps_zero := s.eps_zero.comp (g.tendsto_fst s)
    side j := s.side j.1
    t j := g.snow.t (g.atIndex s j.1 j.2)
    price _ := g.snow.price _
    t_le j := by
      unfold atIndex
      split
      · assumption
      · exact (g.fits s j.1).choose_spec }
  ix := Prod.fst
  eps _ := rfl
  side _ := rfl
  follows := g.tendsto_fst s

lemma trim_inner {f : ι × g.snow.ι → ℝ} {r : ι → ℝ}
    (h : ∀ i, Tendsto (fun k => f (i,k)) g.snow.U (𝓝 (r i))) :
    trim (g.U s) f = trim (g.U s) (fun j => r j.1) := by
  rw [← sub_eq_zero, ← trim_sub, ← map_zero (algebraMap ℝ (RealGerm (g.U s))), trim_tendsto_iff]
  intro a ha
  refine (g.eventually_iff s).mpr (.of_forall fun i => ?_)
  exact (show Tendsto (fun k => f (i,k) - r i) _ (𝓝 0) from
    (sub_self (r i)) ▸ (h i).sub_const _).eventually ha

lemma tends_trim {f : ι → ℝ} {r : ℝ} :
    trim (g.U s) (fun j => f j.1) = liftH r ↔ Tendsto f s.U (𝓝 r) := by
  change trim _ _ = algebraMap ℝ (RealGerm (g.U s)) r ↔ _
  rw [trim_tendsto_iff]
  refine ⟨fun h a ha => ?_, fun h => h.comp (g.tendsto_fst s)⟩
  have h' : ∀ᶠ j : ι × g.snow.ι in g.U s, f j.1 ∈ a := h.eventually ha
  exact ((g.eventually_iff s).mp h').mono fun _ hi => hi.exists.choose_spec

end ColdLimit

variable {s : Season ι} {X : ThermalReg s.thermalScale}
variable (g : ColdLimit v)

lemma Tile.Uniform.firm {X : Type} {p : Tile X} (hp : p.Uniform) : p.gen.Firm := by
  intro σ
  obtain ⟨z,hz,he⟩ := hp σ
  exact ⟨fun _ => z, Layout.pure_const _ _, fun _ => hz, he⟩

lemma Tile.Balanced.volume {X : Type} [Fintype X] [Nonempty X] {p : Tile X}
    (h : p.Balanced v) (hp : p.Uniform) (side : Side) :
    Tendsto (fun k => p.gen.vol ⟨_, g.snow.price k, side⟩ + p.pay) g.snow.U (𝓝 0) := by
  have ht := p.gen.tendsto_coldVolume g.tight (.zero _) side
  simp_rw [Pi.zero_apply, fee_const _ _ p.gen.vec_ne, add_zero] at ht
  rw [← tendsto_nhds_unique (ht.add_const _) (h side)]
  simpa only [Gen.thaw_zero] using (g.snow.vol p.gen hp.firm (.zero _) side).add_const p.pay

variable [Sound]

/-- Switch-stable with cold volume zero. -/
structure UniformZeroVolume (p : Series s X) : Prop where
  uniform (i) : (p.tile i).Uniform
  zero : vol (p.lat (g.model s)) = 0

lemma uniform_zeroVolume_of_balanced (p : Series s X) (h : ∀ i, (p.tile i).Balanced v)
    (hp : ∀ i, (p.tile i).Uniform) : UniformZeroVolume g p := by
  refine ⟨hp, ?_⟩
  rw [Series.vol_lat]
  refine (g.trim_inner s (r := fun _ => 0) (fun i => ?_)).trans ?_
  · exact ((h i).volume g (hp i) (s.side i)).comp (g.tends_at s i)
  · simp

lemma uniform_zeroVolume_of_gem (p : Series s X) (h : ∀ i, (p.tile i).Gem) : UniformZeroVolume g p :=
  ⟨fun i => (h i).uniform, p.vol_zero _ h⟩

lemma Figure.uniform_zeroVolume (p : Figure s X) : UniformZeroVolume g p.toSeries :=
  uniform_zeroVolume_of_gem g _ p.gem

lemma Board.call_ice {p q : Series s X} (d : Board p q)
    (hp : UniformZeroVolume g p) (hq : UniformZeroVolume g q) (r : ℝ) :
    call (p.lat (g.model s)) (q.lat (g.model s)) r =
      trim (g.U s) (fun j => d.ice v r j.1) := by
  rw [d.call_fee _ r hp.zero]
  refine g.trim_inner s (fun i => ?_)
  exact ((d.bin i).snow_heat _ _ r g.snow (hp.uniform i) (hq.uniform i) (s.side i)).comp (g.tends_at s i)

lemma ColdLimit.cold_calls (hc : (g.model s).OK) (p q : Figure s X)
    (d : Panel p q) (r : ℝ) :
    Tendsto (d.ice v r) s.U (𝓝 (call (p.pt (g.model s)) (q.pt (g.model s)) r)) := by
  rw [← g.tends_trim s]
  exact (p.lift_call (g.model s) hc q r |>.trans
    (d.call_ice g (p.uniform_zeroVolume g) (q.uniform_zeroVolume g) _)).symm

namespace ColdLimit
variable (hc : (g.model s).OK) (a : Batch s v)
include hc

lemma warm_le (p q : Figure s X) (r : ℝ) :
    call (p.lat (s.warm a)) (q.lat (s.warm a)) r ≤
    liftH (call (p.pt (g.model s)) (q.pt (g.model s)) r) := by
  let d : Panel p q := .box ..
  have hu := (g.cold_calls hc p q d r).add (s.eps_zero.mul_const (Real.log 2))
  rw [zero_mul, add_zero] at hu
  rw [d.call_fee (s.warm a) r (p.vol_lat _)]
  exact (trim_mono (.of_forall fun i =>
    show d.heat r i (a i) ≤ d.ice v r i + s.eps i * Real.log 2 from
      (d.bin i).heat_le _ _ _ g.tight (p.gem i) (q.gem i) (a i) (s.side i))).trans
    (trim_tendsto_iff.mpr hu).le

lemma warm_thin (p q : Figure s X) :
    Thin (p.lat (s.warm a)) (q.lat (s.warm a)) :=
  ⟨_, integrable_call .., fun r _ => g.warm_le hc a p q r⟩

lemma warm_ok [Frames] : (s.warm a).OK where
  signed hX c x y := by
    rw [← Series.lat_wire_zero]
    let p := Figure.wire hX 0
    let q := Figure.signed hX c x y
    exact ⟨g.warm_thin hc a p q, g.warm_thin hc a q p⟩

def twin [Frames] [HasCellAction] [HasInterchange] (hc : (g.model s).OK)
    (hr : Ridge (g.model s)) : Twin v s where
  cold := g.model s
  basic_cold := hc.basic _
  ridge := hr
  basic_warm a := (g.warm_ok hc a).basic _
  contract_call a _ p q r :=
    (HeightGroup.strictMono_liftH.le_iff_le).mp <|
      (p.lift_call (s.warm a) (g.warm_ok hc a) q r).le.trans (g.warm_le hc a p q r)
  cold_calls := g.cold_calls hc
  warm_calls a := Figure.tends_fee _ (g.warm_ok hc a)

end ColdLimit

/-! ### Exact action of finite covers -/

open scoped Matrix.Norms.L2Operator

lemma uniform_zeroVolume_le_of_made (p q : Series s X)
    (h : ∀ i, (p.tile i).Made (q.tile i)) :
    p.lat (g.model s) ≤ q.lat (g.model s) := by
  classical
  let W := (g.model s).W
  change p.lat _ ≤ q.lat _
  refine p.lat_le_of_routes _ (c := W.eps) ?_ ((g.eventually_iff s).mpr ?_)
  · change W.Mild (fun j => W.eps j / W.eps j)
    simpa [div_self (W.eps_pos _).ne'] using W.mild_const 1
  refine .of_forall fun i => ?_
  obtain ⟨hp,E,hE,hm⟩ := h i
  have ht : Tendsto (fun k => W.t (i,k)) g.snow.U (𝓝 0) :=
    g.snow.zero.comp (g.tends_at s i)
  have he := ht.const_mul ‖E‖
  rw [mul_zero] at he
  filter_upwards [he.eventually (ge_mem_nhds (s.eps_pos i))] with k hk
  have hn := (s.eps_pos i).le
  exact Tile.play_routes hp ⟨E, ⟨hn, hE.mono hn, (ThermalPrice.op_iff ..).mpr <|
    le_trans ((le_div_iff₀ (W.t_pos _)).mpr hk)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))⟩, hm⟩

section
variable [HasInterchange]

/-- A family of masks presents the target lattice point, provided
that they cover a GEM representative. -/
lemma frosted_of_cover (q : Series s X) (hq : ∀ i, (q.tile i).Gem)
    (f : ∀ i, Tile (X i)) (R : ℝ)
    (h : ∀ i, Tile.Covers v (R * s.eps i) (f i) (q.tile i)) :
    ∃ p : Series s X, p.tile = f ∧ UniformZeroVolume g p ∧ p.lat (g.model s) = q.lat (g.model s) := by
  let p : Series s X := ⟨f, (s.mild_const R).of_le fun i =>
    (div_le_iff₀ (s.eps_pos i)).mpr (h i).rad⟩
  have hp := uniform_zeroVolume_of_balanced g p (fun i => (h i).tight) (fun i => (h i).uniform)
  refine ⟨p, rfl, hp, ?_⟩
  choose u hu using fun i => (h i).made
  let t : Series s unitR := ⟨u, (s.mild_const R).of_le fun i =>
    (div_le_iff₀ (s.eps_pos i)).mpr (hu i).2.2.1⟩
  have ht := uniform_zeroVolume_of_balanced g t (fun i => (hu i).1) (fun i => (hu i).2.1)
  have htu : t.lat (g.model s) = (Series.wire unitR 0).lat (g.model s) := by
    rw [Series.lat_wire_zero]
    exact t.lat_scalar _ ht.zero

  apply eq_of_le_of_vol _ (by rw [hp.zero, q.vol_zero _ hq])
  have e := Series.relabel_lat_congr (g.model s)
    (Series.prod_lat_congr (p := q) rfl htu) (Y := X) (fun _ => .prodPUnit ..)
  rw [Series.lat_unit_right] at e
  rw [← e]
  exact uniform_zeroVolume_le_of_made g _ _ (fun i => (hu i).2.2.2)

end

/-! ### Patches as a convexity certificate -/

open scoped unitInterval

namespace ColdLimit

abbrev Pad (X : ThermalReg s.thermalScale) := Floor (g.model s).W ((g.model s).post X)

/-- A lattice point represented by a finite-level family. -/
def Frozen (f : ∀ i, Tile (X i)) (x : g.Pad X) : Prop :=
  ∃ p : Series s X, p.tile = f ∧ UniformZeroVolume g p ∧ p.lat (g.model s) = x

def Painted (t : I) (x y z : g.Pad X) : Prop :=
  ∃ F : ∀ i, Patch (X i),
    g.Frozen (fun i => (F i).tile 0) x ∧
    g.Frozen (fun i => (F i).tile 1) y ∧
    g.Frozen (fun i => (F i).tile t) z

theorem paint_uniq {f : ∀ i, Tile (X i)} {x y : g.Pad X}
    (h : g.Frozen f x) (k : g.Frozen f y) : x = y := by
  obtain ⟨p,rfl,_,rfl⟩ := h
  obtain ⟨q,e,_,rfl⟩ := k
  rw [Series.ext' (fun i => congrFun e i)]

lemma frozen_call {f h : ∀ i, Tile (X i)} {x y : g.Pad X}
    (hx : g.Frozen f x) (hy : g.Frozen h y) (r : ℝ) :
    call x y r =
      trim (g.U s) (fun j => (f j.1).ice (h j.1) 0 r v (s.side j.1)) := by
  obtain ⟨p,rfl,hp,rfl⟩ := hx
  obtain ⟨q,rfl,hq,rfl⟩ := hy
  exact (Board.box p q).call_ice g hp hq r

theorem convex_call {t : I} {x y z x' y' z' : g.Pad X}
    (h : g.Painted t x y z) (h' : g.Painted t x' y' z') (r s' : ℝ) :
    call z z' (ray r s' t) ≤
      algebraMap ℝ _ (1 - (t:ℝ)) * call x x' r +
      algebraMap ℝ _ (t:ℝ) * call y y' s' := by
  obtain ⟨F, fx, fy, fz⟩ := h
  obtain ⟨F', fx', fy', fz'⟩ := h'
  erw [g.frozen_call fz fz', g.frozen_call fx fx', g.frozen_call fy fy',
    ← trim_const_mul, ← trim_const_mul, ← trim_add]
  refine trim_mono (.of_forall fun j => ?_)
  simpa only [ray, mix, mul_zero, zero_add, sub_zero, sub_self, one_mul, zero_mul, add_zero]
    using (F j.1).ice_tile (F' j.1) (0,0) (r,s') g.tight g.conic (s.side j.1) t.property

omit [Sound] in
lemma const_patch {T : Type} (x : Tile T) : ∃ p : Patch T, ∀ r, p.tile r = x := by
  obtain ⟨⟨⟨port,net⟩,mat,hs⟩,a⟩ := x
  let f : ℝ → Legs := fun r => (r,r)
  refine ⟨⟨port,net.map f,mat,hs,f a⟩, fun r => ?_⟩
  have hm (y) : mix r (f y) = y := by unfold mix f; dsimp; ring
  have hi : mix r ∘ f = id := funext hm
  simp only [Patch.tile, hm]
  congr 3
  rw [← Layout.map_comp, hi, Layout.map_id]

lemma painted_const {f : ∀ i, Tile (X i)} {x : g.Pad X}
    (h : g.Frozen f x) (t : I) : g.Painted t x x x := by
  choose F hf using fun i => const_patch (f i)
  refine ⟨F, ?_⟩
  simpa only [hf] using And.intro h (And.intro h h)

lemma Painted.left {t : I} {x y z : g.Pad X}
    (h : g.Painted t x y z) : g.Painted t x x x :=
  g.painted_const h.choose_spec.1 _

lemma Painted.right {t : I} {x y z : g.Pad X}
    (h : g.Painted t x y z) : g.Painted t y y y :=
  g.painted_const h.choose_spec.2.1 _
