module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Freight
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Split
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire

/-!
# Comparing drafts (rank of the total wire)

At a common width, even in the padded setting, sacks of the same limiting
mass have the same limiting total rank if their real widths also have
the same limit. This also compares lamp ν (under bounded unit price).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Topology

variable {I : Type} {M : Machine I} {s : Station I} {x : Qty} {c : ℝ}

abbrev yearReal (y : Qty) : Col → ℝ := fun k => y k

theorem Near.real {y} (h : Near s y x) :
    ∃ z, Tendsto (fun i => yearReal (y i)) s.U.f (𝓝 z) := by
  suffices ∀ k, ∃ z : ℝ, Tendsto (fun i => yearReal (y i) k) s.U.f (𝓝 z) by
    choose z t using this
    exact ⟨z,tendsto_pi_nhds.mpr t⟩
  intro k
  let q := x k + s.pad + 1
  have m : Set.Icc (x k : ℝ) q ∈ s.U.ultra.map (fun i => yearReal (y i) k) :=
    (h.le.and (h.upper k _ zero_lt_one)).mono fun _ g =>
      ⟨Rat.cast_le.mpr (g.1 k), Rat.cast_le.mpr g.2⟩
  obtain ⟨z,_,t⟩ := isCompact_Icc.ultrafilter_le_nhds' _ m
  exact ⟨z,t⟩

namespace Sack

theorem mass_nonneg (s : Station I) (a : Sack M) (i) : 0 ≤ a.mass s i :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Bench.rank_nonneg ..) (Scale.unit_pos ..).le

private theorem calibrate {m r p : I → ℝ} {U : Filter I} {l}
    (n : ∀ i, 0 ≤ m i) (t : Tendsto p U (𝓝 l))
    (e : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, |r i - m i * p i| ≤ m i * ε) :
    ∃ v, Tendsto v U (𝓝 l) ∧ ∀ᶠ i in U, r i = m i * v i := by
  let f i := (r i - m i * p i) / m i
  have k : Tendsto f U (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [e (ε/2) (half_pos he)] with i h
    rcases (n i).eq_or_lt with hi|hi
    · simpa [f,← hi]
    · unfold f
      rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hi,div_lt_iff₀ hi,mul_comm ε]
      exact h.trans_lt (mul_lt_mul_of_pos_left (half_lt_self he) hi)
  refine ⟨fun i => p i + f i,by simpa using t.add k,?_⟩
  filter_upwards [e 1 zero_lt_one] with i h
  rcases (n i).eq_or_lt with hi|hi
  · simpa [← hi] using h
  · unfold f
    rw [mul_add,mul_div_cancel₀ _ hi.ne',add_sub_cancel]

variable {a : Sack M}
  (near : Near s a.year x)
  (allowed : Allowed s.U s.K s.F a.box.use)
  (term : ∀ᶠ i in s.U.f, ∀ j,
    let t := (a.box i).term j
    deg (word t) = t.g ∧ (word t).width = a.year i ∧
    (s.K i).Marked (word t) (a.mark i j) ∧
    (a.mark i j).slots = s.F.slots ∧ s.Gate (a.mark i j))
include near allowed term

theorem test (hx : 0 ≤ x) :
    ∃ R, ∀ᶠ i in s.U.f, ∀ j,
      TestWord s.F (s.K i) R (word ((a.box i).term j)) (a.mark i j) := by
  obtain ⟨q,l⟩ := near.bounded
  refine ⟨q,?_⟩
  filter_upwards [term, near.current, near.le, l, allowed.valid, allowed.fits]
    with i t k e u v f j
  obtain ⟨_,w,m,p,_⟩ := t j
  have sub := a.box.subset_use i j
  exact ⟨⟨sub.trans v,f.mono sub,w.symm ▸ k,w.symm ▸ hx.trans e,
    fun c => by rw [Tokens.widthR,w]; exact Rat.cast_le.mpr (u c)⟩,m,p⟩

theorem calibration (hx : 0 ≤ x) {z vol} {p : Lamps M}
    (hz : Tendsto (fun i => yearReal (a.year i)) s.U.f (𝓝 z))
    (pos : Positive s.U s.K s.F s.s M.book (fun i => (p i).cost) vol) :
    ∃ v, Tendsto v s.U.f (𝓝 (vol z)) ∧ ∀ᶠ i in s.U.f,
      (M.bench i).rank (M.wire i (a.box i)) = a.mass s i * v i := by
  refine calibrate (a.mass_nonneg _) ((pos.continuous.tendsto z).comp hz) fun ε he => ?_
  obtain ⟨R,t⟩ := test near allowed term hx
  obtain ⟨_,_,_,hs⟩ := pos.checks R ε 1 he zero_lt_one
  filter_upwards [hs,t,term] with i g test u
  dsimp only [Function.comp_apply,mass]
  rw [Machine.wire, rank_bipro, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hs :
      |(M.bench i).rank ((M.R i).v ((a.box i).term j).g) / (s.s i).unit (a.mark i j)
        - vol (yearReal (a.year i))| ≤ ε := by
    rw [← (u j).1, ← (u j).2.1]
    exact g.rank (test j)
  have v := (s.s i).unit_pos (a.mark i j)
  rw [div_sub' v.ne', abs_div, abs_of_pos v, div_le_iff₀ v] at hs
  rw [Machine.base, Atom.val, Bench.rank_tensor, mul_assoc, ← mul_sub, abs_mul,
    abs_of_nonneg (Bench.rank_nonneg ..), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [mul_comm] using hs) (Bench.rank_nonneg ..)

end Sack

namespace Sack.Sailed

variable {a : Sack M} (h : a.Sailed s x c)
include h

theorem test (hx : 0 ≤ x) :
    ∃ R, ∀ᶠ i in s.U.f, ∀ j,
      TestWord s.F (s.K i) R (word ((a.box i).term j)) (a.mark i j) :=
  Sack.test h.near h.allowed h.term hx

theorem rank_limit (hx : 0 ≤ x) {z vol} {p : Lamps M}
    (hz : Tendsto (fun i => yearReal (a.year i)) s.U.f (𝓝 z))
    (pos : Positive s.U s.K s.F s.s M.book (fun i => (p i).cost) vol) :
    Tendsto (fun i => (M.bench i).rank (M.wire i (a.box i))) s.U.f (𝓝 (c*vol z)) := by
  obtain ⟨v,hv,e⟩ := calibration h.near h.allowed h.term hx hz pos
  exact (h.converges.mul hv).congr' (e.mono fun _ => Eq.symm)

end Sack.Sailed

/-- Same limiting total cost in lamp. -/
def Level (s : Station I) (p : Lamps M) (a b : Batch M.N) :=
  Tendsto (fun i => (p i).ν (glow p a i) - (p i).ν (glow p b i)) s.U.f (𝓝 0)

theorem Sack.Sailed.level {a b : Sack M} (ha : a.Sailed s x c) (hb : b.Sailed s x c)
    (hx : 0 ≤ x) (gap : Tendsto (fun i => b.year i - a.year i) s.U.f (𝓝 0))
    {p : Lamps M} (h : Foundation s p) :
    Level s p a.box b.box := by
  obtain ⟨z,hz⟩ := ha.near.real
  have kz : Tendsto (fun i => yearReal (b.year i)) s.U.f (𝓝 z) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    have g := tendsto_pi_nhds.mp gap k
    have r : Tendsto (fun i => yearReal (b.year i) k - yearReal (a.year i) k) s.U.f (𝓝 0) := by
      simpa [Function.comp_def] using
        (Rat.continuous_coe_real.tendsto (0 : ℚ)).comp g
    simpa using r.add (tendsto_pi_nhds.mp hz k)
  obtain ⟨vol,hp⟩ := h.positive
  have k := (ha.rank_limit hx hz hp).sub (hb.rank_limit hx kz hp)
  have m := tendsto_bounded h.bound
    (Eventually.of_forall fun i => (h.furnished i).unit_pos.le)
  have t := m.mul k
  rw [sub_self,mul_zero] at t
  refine t.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  unfold glow
  rw [(h.furnished i).toGood.ν_eval,(h.furnished i).toGood.ν_eval,mul_sub]

theorem Level.neutral {p : Lamps M} {a b : Batch M.N} (h : Level s p a b)
    {f : Tape M a b} (hp : ∀ i, (p i).Good)
    (e : Thin s p (fun i => (f.map p i).ker.obj) ∨ Thin s p (fun i => (f.map p i).range.quot)) :
    f.Neutral s p := by
  have d (i) : (p i).ν (f.map p i).ker.obj - (p i).ν (f.map p i).range.quot =
      (p i).ν (glow p a i) - (p i).ν (glow p b i) := by
    rw [Tape.map,(hp i).ν_ker,(p i).ν_coker,sub_sub_sub_cancel_right]
  rcases e with l|r
  · refine ⟨l,?_⟩
    have t := Tendsto.sub l h
    rw [sub_zero] at t
    exact t.congr' (Eventually.of_forall fun i => by dsimp only; rw [← d, sub_sub_cancel])
  · refine ⟨?_,r⟩
    have t := Tendsto.add h r
    rw [add_zero] at t
    exact t.congr' (Eventually.of_forall fun i => by dsimp only; rw [← d, sub_add_cancel])

theorem Level.split {p : Lamps M} {a b : Batch M.N} (h : Level s p a b)
    {f : Tape M a b} (hp : ∀ i, (p i).Good)
    (e : ∀ᶠ i in s.U.f, HalfIso M i (f.val i)) : f.Neutral s p := by
  have t : ∀ᶠ i in s.U.f,
      IsZeroA (f.map p i).ker.obj ∨ IsZeroA (f.map p i).range.quot := by
    filter_upwards [e] with i hi
    obtain ⟨g,eg⟩ := hi
    rcases eg with l|r
    · have m : (f.map p i).Monic := by
        rw [Tape.map]
        refine .of_seq (g := (p i).eye.map (M.fire i g)) ?_
        rw [← Bench.Eye.map_seq,← Machine.fire_seq,l,Machine.fire_id,Bench.Eye.map_aid]
        exact (IsoA.refl _).hom_monic
      left
      apply ((f.map p i).ker.incl_monic.seq m).cancel.mp
      rw [Mor.ker_incl_seq,Mor.seq_zero,Mor.seq_zero]
    · have n : (f.map p i).Epic := by
        rw [Tape.map]
        refine .of_seq (f := (p i).eye.map (M.fire i g)) ?_
        rw [← Bench.Eye.map_seq,← Machine.fire_seq,r,Machine.fire_id,Bench.Eye.map_aid]
        exact (IsoA.refl _).hom_epic
      right
      apply (n.seq (f.map p i).range.proj_epic).cancel.mp
      rw [Mor.seq_range_proj,Mor.zero_seq,Mor.zero_seq]
  apply h.neutral hp
  rcases Ultrafilter.eventually_or.mp t with l|r
  · exact .inl (tendsto_const_nhds.congr' (l.mono fun i h => ((p i).film.isZero h).symm))
  · exact .inr (tendsto_const_nhds.congr' (r.mono fun i h => ((p i).film.isZero h).symm))

theorem Swarm.sailed {a : Batch M.N} (h : Swarm s x a) :
    ∃ y m t, (Sack.mk a y m).Sailed s x t := by
  obtain ⟨y,n,l⟩ := h.width
  obtain ⟨c,k⟩ := h.markers
  obtain ⟨m,g⟩ := s.U.eventually_exists.mp k
  refine ⟨y,m,_,n,h.allowed,h.spare, ?_, tendsto_bounded ⟨c,g.mono fun _ => And.right⟩
    (.of_forall (Sack.mass_nonneg _ _))⟩
  filter_upwards [g,l] with i u v j using ⟨(v j).1,(v j).2,u.1 j⟩

theorem Swarm.rankBound {a : Batch M.N} (h : Swarm s x a)
    {p : Lamps M} (hp : Foundation s p) :
    ∃ c, ∀ᶠ i in s.U.f, (M.bench i).rank (M.wire i (a i)) ≤ c := by
  obtain ⟨y,m,t,k⟩ := h.sailed
  obtain ⟨z,hz⟩ := k.near.real
  obtain ⟨v,pos⟩ := hp.positive
  exact bounded_above (k.rank_limit h.white.nonneg hz pos)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
