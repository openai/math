module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Frames
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Read
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank

/-!
# Lens observation

Suppose a marker corresponds to a frame meter, applied to a fixed anchor point.
Suppose at a prime and a given displacement, every frame cell in the original (high
width) tape specializes tangentially like its shifted counterpart. Then the matrix
coefficient obtained by applying this shift to the anchor satisfies any closed lens
constraint.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

/-- Pullback from whole seed to slit slot. -/
def unpack (t : ℝ) (x : d.seed.Cut) : d.pan.Cut :=
  d.strip t ⊓ d.packQ.pull x

theorem unpack_le (t) (x) : d.unpack t x ≤ d.strip t := inf_le_left

theorem pack_unpack (t x) : d.packQ.push (d.unpack t x) = x := by
  rw [unpack,Mor.push_inf_pull,d.pack_strip,top_inf_eq]

theorem unpack_rank (t x) : rk (d.unpack t x) = rk x := by
  rw [← ((d.pack_monic t).mono (d.unpack_le _ _)).rk_push,d.pack_unpack]

theorem unpack_le_mark (t) {x} {E} (h : x ≤ (d.tag t).cell E) :
    d.unpack t x ≤ ((d.T d.w).mark (d.slit t)).cell E := by
  apply ((d.pack_monic t).push_le_push (d.unpack_le _ _)
    ((d.valid _).cell_le (d.Sfit t) E)).mp
  rwa [d.pack_unpack]

variable {p : Nat.Primes}

/-- Asymptotic overlap condition (here on the tape pan). -/
def Meets (e : (d.P.place p).Eval) (x y : d.pan.Cut) :=
  Tendsto (fun r =>
    let sp := d.P.sp p 0 r d.pan
    e.dx (sp x) (sp y) / r) (𝓝[>] 0) (𝓝 0)

variable {d} {e : (d.P.place p).Eval} [EvalRank]

theorem Meets.positive {x y} (m : d.Meets e x y) (h : 0 < rk x) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      let sp := d.P.sp p 0 r d.pan
      0 < e.len (sp x ⊓ sp y).obj := by
  filter_upwards [self_mem_nhdsWithin, m.eventually (gt_mem_nhds h)] with r hr md
  have q := (e.gap_le_dx ((d.P.place p).isLocal_reduce ..) _ _).trans_lt
    ((div_lt_iff₀ hr).mp md)
  rwa [Place.Eval.gap,len_sp e hr,mul_comm,sub_lt_self_iff] at q

theorem Meets.rect (hp : p ∈ d.U)
    {j : ℤ} {S} (hs : MeasurableSet S) (hb : d.c.Bound p e j S)
    {t} (ht : t = j * logPrime p)
    {x y} (m : d.Meets e (d.unpack 0 x) (d.unpack t y)) (h : 0 < rk x)
    {F G} (hf : MeasurableSet F) (hg : MeasurableSet G)
    (hx : x ≤ (d.tag 0).cell F) (hy : y ≤ (d.tag t).cell G) :
    ∃ a ∈ F, ∃ b ∈ G, d.K a b ∈ S := by
  by_contra! bad
  obtain ⟨C,r₀,lens⟩ := SlotTape.exists_reads hp j (d.Sfit 0)
  have sub : d.slit t ≤ C := by
    simpa only [pitch,slit,shift_zero,ht] using lens.pitch_le
  obtain ⟨r,pos,rr⟩ := ((m.positive (by rwa [d.unpack_rank])).and
    (show ∀ᶠ r in 𝓝[>] 0, r ∈ Ioc 0 r₀ from Ioc_mem_nhdsGT lens.pos)).exists
  have reads : (d.T d.w).Reads d.U p j (d.slit 0) C r :=
    { lens with pos := rr.1, le := rr.2.trans lens.le }
  apply pos.not_ge
  refine LE.le.trans_eq ?_ (d.v.len_rect_zero reads e hs hb hf hg bad)
  apply eval_mono
  apply inf_le_inf
  · exact (d.P.spec p).sp_mono _ _ _ (d.unpack_le_mark _ hx)
  · exact (d.P.spec p).sp_mono _ _ _
      ((d.unpack_le_mark _ hy).trans ((d.valid _).mark_mono sub lens.tgt G))

/-- Observe a motion by its effect on the frame.

A common event of the frames (second shifted) meets itself. Specialization at small
depth then has positive evaluated overlap, so force the response on arbitrarily
small neighborhoods using the lens law. -/
theorem Chart.Frames.observe {c : d.Chart} (f : c.Frames)
    {o} (origin : ∀ t, (f.frame t).Read (d.tag t) (fun g => d.turn g o))
    (hp : p ∈ d.U) (j : ℤ) {t} (ht : t = j * logPrime p) {a}
    (matchup : ∀ D, d.Meets e (d.unpack 0 ((f.frame 0).cell D))
      (d.unpack t (((f.frame t).shift a⁻¹).cell D)))
    {S} (hs : IsClosed S) (hb : d.c.Bound p e j S) :
    d.K o (d.turn a o) ∈ S := by
  have := d.seed_nontrivial
  obtain ⟨g,hg⟩ := Measure.nonempty_support (NeZero.ne (f.frame 0).measure)
  rw [← d.turn_K g]
  by_contra out
  have n : ∀ᶠ p in 𝓝 (d.turn g o, d.turn g (d.turn a o)), d.K p.1 p.2 ∉ S :=
    d.v.continuousK.tendsto (d.turn g o, d.turn g (d.turn a o)) (hs.isOpen_compl.mem_nhds out)
  obtain ⟨A,ha,B,hb',bad⟩ := mem_nhds_prod_iff.mp n
  obtain ⟨F,fa,of',f0⟩ := mem_nhds_iff.mp ha
  obtain ⟨G,gb,og,g0⟩ := mem_nhds_iff.mp hb'
  let D := (fun b => d.turn b o) ⁻¹' F ∩ (fun b => d.turn b (d.turn a o)) ⁻¹' G
  have ct (x) : Continuous (fun b => d.turn b x) :=
    d.turn_cont.comp (continuous_id.prodMk continuous_const)
  have od : IsOpen D := (of'.preimage (ct _)).inter (og.preimage (ct _))
  have pos := (Measure.mem_support_iff_forall _).mp hg D (od.mem_nhds ⟨f0,g0⟩)
  rw [Meter.measure_apply _ od.measurableSet, ENNReal.ofReal_pos, Sb.rk_bot, sub_zero] at pos
  have no : ¬ ∃ x ∈ F, ∃ y ∈ G, d.K x y ∈ S := by
    rintro ⟨x,xf,y,yg,good⟩; exact @bad (x,y) ⟨fa xf,gb yg⟩ good
  refine no <| (matchup D).rect hp hs.measurableSet hb ht pos
    of'.measurableSet og.measurableSet ?_ ?_
  · rw [(origin _).cell_eq of'.measurableSet]
    exact Meter.cell_mono _ od.measurableSet ((ct _).measurable of'.measurableSet)
      inter_subset_left
  · rw [(origin _).cell_eq og.measurableSet,
        ((f.frame t).read_self.shift a⁻¹).cell_eq od.measurableSet]
    refine Meter.cell_mono _ ((measurable_id.mul_const _) od.measurableSet)
      ((ct _).measurable og.measurableSet) ?_
    intro b bD
    have hh : d.turn (b * a⁻¹) (d.turn a o) ∈ G := bD.2
    rwa [d.turn_mul,d.turn_inv] at hh

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
