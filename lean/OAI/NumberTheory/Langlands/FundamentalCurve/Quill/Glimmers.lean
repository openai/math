module

import Mathlib.Topology.MetricSpace.Isometry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Glimmer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.PageCover
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointCore
import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Basebeat
import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Unwind
import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Doff
import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Wind
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-! # Glimmers imply actual return -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Quill

open ArithmeticIntersections Arith Simulation
open scoped Ac

variable {R : Arith} {C : Ac.{0}} [Tensor C] [Abel C] [Measured C]
  (q : Quill R C) (x : Point R)

variable {q} (hi : ∀ z : Point R, Compared (q.film z))
include hi

theorem face_size (c : q.D) (u : Sb (q.P c)) :
    (q.truth x).size (q.ops.push u.proj (q.sign c)) = q.face x c u := by
  let i := q.film x
  have k : i.sub u = (i.map u.proj).pull ⊥ := by
    rw [Mor.pull_bot]; change _ = ((q.film x).map _).ker
    rw [← (hi x).exact.sub_ker,Sb.ker_proj]
  unfold Truth.size
  rw [(q.truth x).push]
  change rk ((i.map u.proj).push _) = gap _ (i.sub u)
  rw [k,← Mor.gap_gc,gap_eq,sup_bot_eq,Sb.rk_bot,sub_zero]

private abbrev charge (q : Quill R C) (x : Point R) (c : q.D) :=
  len x.rep.D (q.answer x c).quot

private theorem charge_u (c : q.D) (u : Sb (q.P c)) (hu : rk u = rk (q.answer x c)) :
    len C u.quot = charge q x c := by
  apply add_left_cancel
  change rk u + _ = rk u + _
  exact ((len C).sb_add_quot _).trans (by
    rw [hu, ← (hi x).size]
    exact ((len _).sb_add_quot _).symm)

omit hi [Measured C] in
private theorem charge_pos (c : q.D) (h : ∀ u, q.answer x c ≠ (q.film x).sub u) :
    0 < charge q x c := by
  refine lt_of_le_of_ne ((len _).nonneg _) fun hn => h ⊤ ?_
  have e := (len x.rep.D).sb_add_quot (q.answer x c)
  change rk (q.answer x c) + charge q x c = _ at e
  rw [← hn,add_zero] at e
  rw [AF.sub_top]
  exact eq_of_le_of_rk_ge le_top (by rw [e,Sb.rk_top])

private theorem stiff [LengthComplete C] (c : q.D)
    (h : ∀ u, q.answer x c ≠ (q.film x).sub u) :
    ∃ δ, 0 < δ ∧ ∀ u, rk u = rk (q.answer x c) → δ ≤ q.face x c u := by
  have sc := AF.scales_one_iff.mpr ⟨(hi x).exact,(hi x).size⟩
  have iso : Isometry (fun u : Sb (q.P c) => (q.film x).sub u) :=
    Isometry.of_dist_eq fun u v => by rw [Sb.dist_eq,Sb.dist_eq,sc.sbDist_eq]
  have cl := iso.isClosedEmbedding.isClosed_range
  obtain ⟨r,hr,b⟩ := Metric.isOpen_iff.mp cl.isOpen_compl (q.answer x c)
    (fun ⟨u,e⟩ => h u e.symm)
  refine ⟨r/2, half_pos hr, fun u hu => ?_⟩
  let a := q.answer x c
  let v := (q.film x).sub u
  have le : r ≤ gap v a + gap a v :=
    le_of_not_gt fun e => b (show dist v a < r from e) ⟨u,rfl⟩
  have eq : gap v a = gap a v := by
    have k : rk v = rk a := (sc.sb_eq u).trans hu
    rw [gap_eq,gap_eq,k,sup_comm]
  change r/2 ≤ gap a v
  linarith only [le,eq]

variable [TensorMeasured C] {x} {M : R.C} {a b c : q.D} {ε : ℝ}

private theorem pushback [Peel] (hc : CanSimulate C) (pr : q.Printed)
    (ratio : x.coord ∈ Point.ratioSet R.deg) [IsTorsion M]
    (f : Mor a b) {r : Mor (q.U b) M} (hx : ExactA (q.U.map f) r) (he : r.Epic)
    (g : Glimmer q x M c (b ⊗ₒ c) ε) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (floor : ∀ u, rk u = rk (q.answer x c) →
      p * charge q x c + ε ≤ q.face x c u) :
    p * (x M - ε) * charge q x c / 4 ≤ ε := by
  have fills : ∀ {L} (_eq : L = q.U.seq g.F)
      (k : Reel q.JT (q.film x) L),
      Fills (k.bench f) (q.region g.A) := by
    rintro _ rfl k
    exact k.fills g.right (hi x) hi g.A g.μ g.pos.le g.upper f
  have len_eq : len x.rep.D (Reel.Can g.p.L f) = len x.rep.D (g.F M) := by
    rw [g.fromF]
    exact Reel.can_len g.right f hx he
  have seen : Seen (q.truth x) (q.region g.A) (q.sign c) p := by
    rintro u hu _ ⟨z,hz,rfl⟩
    change _ ≤ (q.truth z).size _
    rw [face_size z hi,charge_u x hi c u hu]
    exact le_of_add_le_add_right ((floor u hu).trans (g.near z hz u))
  apply le_of_mul_le_mul_left _ g.pos
  rw [← mul_div_assoc, ← mul_assoc,mul_left_comm g.μ p]
  refine le_trans (b := p * len x.rep.D (Reel.Can g.p.L f) * charge q x c / 4) ?_ (le_trans ?_ g.error)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (g.lower.trans_eq len_eq.symm) hp.le)
      ((len x.rep.D).nonneg _)) (by norm_num)
  · exact (Peel.bound (q.truth x) _ hc (hi x)
      (g.supply.well.approaches x g.cost pr (hi x) ratio)
      (g.supply.delivered f (hi x).exact.rightExact hx he)
      (fills g.fromF _) (q.region_possible hi _) seen hp hp').trans
      (doff (q.truth x) g.supply.rolling f c)

/-- **Return:** if the neutral wire category admits simulation, glimmers force
the answers (images of page inscriptions) to belong to the original wires. -/
theorem Glimmers.returns [Peel] [LengthComplete C]
    (hc : CanSimulate C) (pr : q.Printed) (ratio : x.coord ∈ Point.ratioSet R.deg)
    [IsTorsion M] (g : Glimmers q x M) (hm : 0 < x M) (c : q.D) :
    ∃ u, q.answer x c = (q.film x).sub u := by
  by_contra! h
  obtain ⟨a,b,f,r,hx,he⟩ := pr M
  obtain ⟨δ,hd,k⟩ := stiff x hi c h
  let v := charge q x c
  have hv : 0 < v := charge_pos x c h
  let p := min 1 (δ/2/v)
  have hp : 0 < p := by unfold p; positivity
  have vp : p*v ≤ δ/2 := (le_div_iff₀ hv).mp (min_le_right ..)
  obtain ⟨e,he₀,he'⟩ := exists_between (show 0 < min (δ/2) (min (x M/2) (p*(x M/2)*v/4)) by
    positivity)
  rw [lt_min_iff, lt_min_iff] at he'
  obtain ⟨z⟩ := g c (b ⊗ₒ c) e he₀
  have floor (u) (hu : rk u = rk (q.answer x c)) : p*v+e ≤ q.face x c u := by
    refine le_trans ?_ (k u hu)
    linarith only [vp, he'.1]
  have lt := (pushback hi hc pr ratio f hx he z hp (min_le_left ..) floor).trans_lt he'.2.2
  apply lt.not_ge
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith only [he'.2.1]) hp.le) hv.le) (by norm_num)

end OAI.NumberTheory.Langlands.FundamentalCurve.Quill
