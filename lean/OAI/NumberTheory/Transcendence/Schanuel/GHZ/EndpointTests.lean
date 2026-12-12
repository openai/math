module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Deficit
public import OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison.Deviation
public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.HeightBounds

/-!
# Height bounds for balanced endpoints
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat

open Presentation Circuit Filter Topology Tensor Tensor.Flat Places ShiftedLattice Figure

variable {ι : Type} {s : Season ι} {v : Profile}

open ModeTests

/-! ## Stamp condition -/

section stamp

variable {X Y : Type}

/-- A single full labeling of ports. -/
def Labelled (p : Tile X) : Prop :=
  ∃ e : X ≃ p.gen.portLayout.port, p.gen.mat = probe e

namespace Labelled
variable {p : Tile X} {q : Tile Y}

lemma wire [Fintype X] [Nonempty X] (x : ℝ) : Labelled (Tile.wire X x) := by
  classical
  refine ⟨.refl _, ?_⟩
  ext i j
  simp [Tile.wire, Gen.wire_mat, probe_apply, Matrix.one_apply]

lemma rows (h : Labelled p) (e : Y ≃ X) : Labelled (p.rows e) := by
  obtain ⟨l,hl⟩ := h
  refine ⟨e.trans l, ?_⟩
  ext i j
  change p.gen.mat (e i) j = _
  rw [hl]
  rfl

lemma prod (hp : Labelled p) (hq : Labelled q) : Labelled (p.prod q) := by
  classical
  obtain ⟨l,hl⟩ := hp
  obtain ⟨m,hm⟩ := hq
  refine ⟨l.prodCongr m, ?_⟩
  ext ⟨i,j⟩ ⟨r,s⟩
  change p.gen.mat i r * q.gen.mat j s = probe (l.prodCongr m) _ _
  rw [hl, hm]
  simp [probe_apply, ite_and]
  split_ifs <;> rfl

lemma fixed (h : Labelled p) (σ : Arch) (i j) : σ (p.gen.mat i j) = p.gen.mat i j := by
  classical
  obtain ⟨l,hl⟩ := h
  rw [hl, probe_apply]
  split <;> simp

private lemma heightBound_probe [Fintype X] [Fintype Y] (μ : Law)
    {f : X → Y} (hf : Function.Injective f) :
    HeightBound μ 0 (probe f) := by
  classical
  exact HeightBound.one.submatrix hf Function.injective_id

lemma heightBound [Fintype X] (h : Labelled p) (μ : Law) : HeightBound μ 0 p.gen.mat := by
  obtain ⟨l,hl⟩ := h
  rw [hl]
  exact heightBound_probe μ l.injective

end Labelled
end stamp

section

variable {X Y : ThermalReg s.thermalScale} [Sound]

/-- Both tiles labelled, sharing portLayout. -/
structure Stamped (p q : Figure s X) : Prop where
  same (i) : (p.tile i).gen.portLayout = (q.tile i).gen.portLayout
  lp (i) : Labelled (p.tile i)
  lq (i) : Labelled (q.tile i)

namespace Stamped

variable [Frames] {p p' : Figure s X}

lemma wire (hX : X.Warm) (x : ℝ) : Stamped (Figure.wire hX x) (Figure.wire hX x) :=
  ⟨fun _ => rfl, fun _ => Labelled.wire _, fun _ => Labelled.wire _⟩

lemma relabel_right (h : Stamped p p') (e : ∀ i, X i ≃ X i) :
    Stamped p (p'.relabel e) :=
  ⟨h.same, h.lp, fun i => (h.lq i).rows _⟩

lemma prod {q q' : Figure s Y} (h : Stamped p p') (k : Stamped q q') :
    Stamped (p.prod q) (p'.prod q') :=
  ⟨fun i => congrArg₂ PortLayout.prod (h.same i) (k.same i),
    fun i => (h.lp i).prod (k.lp i), fun i => (h.lq i).prod (k.lq i)⟩

end Stamped
end

/-! ## VolumeComparison applied to switch rows -/

section judge

variable {X : Type} {p q : Tile X} (b : Bin p.gen.portLayout q.gen.portLayout)

@[implicit_reducible] def test (t r : ℝ) : RowTest X :=
  ⟨b.gen p q, fun j => b.score p q r j / t⟩

lemma eval_test (hp : Labelled p) (hq : Labelled q) (t r : ℝ) (σ : Arch) :
    (test b t r).eval σ = b.thaw p q r t := by
  apply Gen.mk.injEq .. |>.mpr
  refine ⟨rfl, heq_of_eq ?_⟩
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply, mul_comm]
  apply congrArg
  change σ (b.fill p.gen.mat q.gen.mat i j) = b.fill p.gen.mat q.gen.mat i j
  by_cases hj : j ∈ Set.range b.ports
  · obtain ⟨(j|j),rfl⟩ := hj
    · rw [show b.ports (.inl j) = b.inL j from rfl, Bin.fill_inL]
      exact hp.fixed ..
    · rw [show b.ports (.inr j) = b.inR j from rfl, Bin.fill_inR]
      exact hq.fixed ..
  rw [b.fill_void _ _ i hj, map_zero]

lemma score_test (t r : ℝ) : PeriodRelations.Score.IsScore b.dst.net (test b t r).score :=
  (PeriodRelations.Score.IsScore.atom b.y (fun a => (bif a then q.pay + -r else p.pay) / t)).pull
    b.tagAt.local_atom

variable [Fintype X]

lemma heightBound_test (hp : Labelled p) (hq : Labelled q) (μ : Law) (t r : ℝ) :
    HeightBound μ 1 (test b t r).g.mat := by
  have m := ((hp.heightBound μ).mul (Labelled.heightBound_probe _ b.injL)).add
    ((hq.heightBound μ).mul (Labelled.heightBound_probe _ b.injR))
  simp only [add_zero] at m
  exact m

lemma bound_test [VolumeComparison.DeviationBound] (hv : v.Tight) (hc : PeriodRelations.Score.Conic v)
    [Nonempty X] (hp : Labelled p) (hq : Labelled q)
    (size : (Fintype.card b.dst.port : ℝ) = 2 * Fintype.card X)
    {t : ℝ} {μ : Law} (β : JointMean μ v t) (side : Side) (r : ℝ) {g : ℝ} (hg : 0 < g)
    (C : ℝ)
    (hcst : ∀ u : Sample v t,
      |b.ice p q r v side - b.heat p q r ⟨_,u.P,side⟩| ≤ C) :
    β.arch (fun u => b.ice p q r v side - b.heat p q r ⟨_,u.P,side⟩) ≤
      2000000 * (t + g + t^2 * Real.log (2 * Fintype.card X)/g + t + b.dst.rad) := by
  let n : ℝ := Fintype.card X
  have hn : 0 < n := by unfold n; positivity
  have he := VolumeComparison.DeviationBound.compare hv hc β side (test b t r)
    (d := Fintype.card b.dst.port) (by exact_mod_cast Fintype.card_pos)
    hg (score_test ..) (RowTest.hasRoom_port _) (heightBound_test b hp hq μ t r)
    (fun _ => RowTest.ofPort _) (n*C)
  let f (u : Sample v t) := b.ice p q r v side - b.heat p q r ⟨_,u.P,side⟩
  have hl : SampleLogBounded f := SampleLogBounded.bdd C hcst
  refine (β.mono hl hl.abs (fun _ => le_abs_self _)).trans ?_
  apply le_of_mul_le_mul_left _ hn
  rw [← mean_const_mul]
  refine le_trans ?_ (he.trans ?_)
  · apply le_of_eq; apply congrArg
    funext u
    have hs : (fun j => t * (test b t r).score j) = b.score p q r :=
      funext fun j => mul_div_cancel₀ _ β.tpos.ne'
    rw [eval_test b hp hq, hs, Gen.total, Gen.coldTotal, abs_sub_comm (_*_), ← mul_sub]
    change n * |f u| = min _ |n * f u|
    rw [abs_mul, abs_of_pos hn, min_eq_right (mul_le_mul_of_nonneg_left (hcst u) hn.le)]
  · rw [VolumeComparison.error, size, show (test b t r).g.portLayout = b.dst from rfl]
    unfold n
    exact le_of_eq (by ring)

end judge

private lemma compact_bin {l r : PortLayout} (h : l = r) :
    ∃ b : Bin l r, b.dst.rad ≤ l.rad ∧ Fintype.card b.dst.port = 2 * Fintype.card l.port := by
  subst r
  refine ⟨Bin.trim l 0, ?_, ?_⟩
  · simpa [l.rad_nonneg] using Bin.rad_trim l 0
  · change Fintype.card (l.port × Bool) = _
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm]

variable {X : ThermalReg s.thermalScale} [Sound] {p q : Figure s X}

private lemma stamped_board (h : Stamped p q) :
    ∃ b : Board p.toSeries q.toSeries,
      ∀ i, (Fintype.card (b.bin i).dst.port : ℝ) = 2 * Fintype.card (X i) := by
  choose bin rad size using fun i => compact_bin (h.same i)
  refine ⟨⟨bin,p.rad.of_le fun i =>
    div_le_div_of_nonneg_right (rad i) (s.eps_pos i).le⟩, ?_⟩
  intro i
  obtain ⟨e,-⟩ := h.lp i
  rw [Fintype.card_congr e]
  exact_mod_cast size i

variable [VolumeComparison.DeviationBound] [Frames] [HasCellAction]

/-- Endpoint deficit at any strike bounded independently of strike,
on the scale of the square root of the register rate. -/
lemma Game.bridge (t : Game s v) (hX : X.Warm) (h : Stamped p q)
    (r : ℝ) {g : ℝ} (hg : 0 < g) :
    t.loss p q r ≤ 2000000 * (g + X.rate / g) := by
  obtain ⟨b,hb⟩ := stamped_board h
  have hrate : Tendsto (fun i => s.eps i ^ 2 * Real.log (2 * Fintype.card (X i)))
      s.U (𝓝 X.rate) := by
    have h' : Tendsto (fun i => s.eps i ^ 2 * Real.log (Fintype.card (X i)))
        s.U (𝓝 X.rate) := hX.hasRate
    have k := ((s.eps_zero.pow 2).mul_const (Real.log 2)).add h'
    rw [sq, zero_mul, zero_mul, zero_add] at k
    refine k.congr fun i => ?_
    rw [Real.log_mul (by norm_num) (by positivity), mul_add]
  have hrad : Tendsto (fun i => (b.bin i).dst.rad) s.U (𝓝 0) := by
    refine (b.rad.tendsto (fun i => div_nonneg (PortLayout.rad_nonneg _) (s.eps_pos i).le)).congr
      fun i => mul_div_cancel₀ _ (s.eps_pos i).ne'
  have he := ((((s.eps_zero.add_const g).add (hrate.div_const g)).add s.eps_zero).add
    hrad).const_mul 2000000
  rw [zero_add, add_zero, add_zero] at he
  have k := t.panel p q b r
  refine le_of_tendsto_of_tendsto k.average he ?_
  obtain ⟨C,hC⟩ := k.bounded
  filter_upwards [hC] with i hi
  exact bound_test (b.bin i) t.tight t.conic (h.lp i) (h.lq i) (hb i)
    (t.bath i) (s.side i) r hg C hi

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Repeat
