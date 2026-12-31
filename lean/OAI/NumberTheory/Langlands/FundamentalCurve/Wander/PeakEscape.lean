module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wander.Spark
public import OAI.NumberTheory.Langlands.RecordGauge
public import OAI.NumberTheory.Langlands.FundamentalCurve.PointCore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic
import OAI.NumberTheory.Langlands.GaugeAverage
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic

/-! # Escape from a family of compact points by a limiting peak test -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wander

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} [R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G] {D : R.wires.SubRightAct G}
    (h : D.WspLaws) {X : R.N} {p s : R.wires.pred X}

local notation "A" => R.ofN X

include h

lemma dcode {Y} (r : D.DRecord p s Y) (x : D.Pt) :
    rk (D.wsp x s ⊔ D.wsp x p) = (A).rank - x Y := by
  have e := WireSys.SubRightAct.DRecord.wsp_gap h r x
  rw [gap_eq, h.wsp_rank x r.pl] at e
  rwa [sub_right_comm, sub_left_inj] at e

lemma dtors {Y} (r : D.DRecord p s Y) (x : D.Pt)
    (hex : D.wsp x s ⊔ D.wsp x p = ⊤) : x Y = 0 ∧ IsTorsion Y := by
  have e := dcode h r x
  rw [hex, show rk (⊤ : R.wires.pred X) = (A).rank from Sb.rk_top _] at e
  have z : x Y = 0 := by linarith
  exact ⟨z, (_ : Arith).rk_eq_zero.mp
    (((x.rk_le Y).trans_eq z).antisymm ((_ : Arith).rk_nonneg Y))⟩

private lemma packet
    (hp : D.sub.mem p) (rp : (A).Rational p) (y : (A).Clear s) :
    ∃ N, D.DRecord p s N :=
  ⟨_, hp, h.clear_mem y, h.descend_rat hp rp, h.descend_rat (h.clear_mem y) y.asRat,
    ⟨IsoA.refl _⟩⟩

lemma dcost {Y} (r : D.DRecord p s Y) :
    cost (A) p s = (D.sub.horiz false).R.deg (Y ⊗ₒ Y) := by
  let m := (D.sub.horiz false).realize
  exact (cost_eq (r.realize h)).trans ((R.deg_iso (m.tc.mul Y Y)).trans (m.deg_eq _))

/-- A sequence in K escaping to generic, testing a fixed large slot p
against specializations of a smaller slot s. Their squared overlap
cost stays positive. Pass one clear cut in which no one in K detects
the overlap, but still positive cost, hence another point. -/
lemma peak_escape [HavePointCore] (sp : Spark R) (K : Set D.Pt)
    (sep : TopologicalSpace.IsSeparable K)
    (seq : ℕ → D.Pt) (mem : ∀ n, seq n ∈ K)
    (esc : Tendsto (fun n => (seq n).toPoint) atTop (𝓝 (Point.generic _)))
    (hp : D.sub.mem p) (rp : (A).Rational p)
    (hs : D.sub.mem s) (rs : (A).Rational s)
    (split : ∀ x ∈ K, ∃ y, D.wsp x p ⊔ D.wsp y s = ⊤)
    {δ} (d : 0 < δ) (charge : ∀ x ∈ K, δ ≤ cost (A) p (D.wsp x s)) :
    ∃ x, x ∉ K := by
  by_contra! all
  obtain ⟨W,cW,dW⟩ := sep
  have := cW.to_subtype
  have asym (x : W) :
      Tendsto (fun n => rk (D.wsp x p ⊔ D.wsp (seq n) s)) atTop (𝓝 (A).rank) := by
    have c := h.wsp_clear x hp
    obtain ⟨N,r⟩ := packet h hs rs c
    obtain ⟨y,e⟩ := split x (all x)
    have g : IsTorsion N := (dtors h r y (by rw [h.wsp_fixed y c]; exact e)).2
    have t : Tendsto (fun n => seq n N) atTop (𝓝 0) := by
      have ty := ((Point.continuous_apply N).tendsto _).comp esc
      simpa using! ty
    convert (t.const_sub (A).rank) using 1
    · ext n
      simpa only [h.wsp_fixed (seq n) c] using dcode h r (seq n)
    · rw [sub_zero]
  obtain ⟨q,c,qc,eq⟩ := sp (A) (R.neutral_ofN _) rp
    _ (fun n => h.wsp_clear (seq n) hs) (fun n => charge _ (mem n)) _ asym
  obtain ⟨N,r⟩ := packet h hp rp c
  have eW (x : D.Pt) (hx : x ∈ W) : x N = 0 ∧ IsTorsion N :=
    dtors h r x (by rw [sup_comm, h.wsp_fixed _ c]; exact eq ⟨x,hx⟩)
  obtain ⟨u, hu⟩ := closure_nonempty_iff.mp ⟨_, dW (all (seq 0))⟩
  have tor := (eW u hu).2
  let H := (D.sub.horiz false).R
  have hc : 0 < H.deg (N ⊗ₒ N) := (d.trans_le qc).trans_eq (dcost h r)
  have sz := (IsBoundedSize.degree H).toIsTorsionSize
  have np : 0 < H.deg N :=
    (sz.nonneg N).lt_of_ne (fun e => hc.ne' (sz.tensor_eq_zero e.symm _))
  obtain ⟨y,-,hy⟩ := Point.exists_ratio_le sz N np N
  have pos : 0 < y N := (div_pos hc np).trans_le hy
  let x : D.Pt := ⟨y, fun h => pos.ne' (h.torsion N)⟩
  have cl : IsClosed {x : D.Pt | x N = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  exact pos.ne' (closure_minimal (fun z hz => (eW z hz).1) cl (dW (all x)))

end OAI.NumberTheory.Langlands.FundamentalCurve.Wander
