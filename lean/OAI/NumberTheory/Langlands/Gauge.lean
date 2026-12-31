module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap
public import OAI.NumberTheory.Langlands.PointInterval
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import Mathlib.Tactic.Linarith

/-!
# Gauges

In an interval-generated category, any coherent X has a gauge: a constant
and two rational wire cuts measuring every probe via one pairing (gap).
Use two interval covers as a presentation of X. The probe reads X as size
of generators minus the rank of relations. Encoding the relations by a graph
on the pair of wires makes this rank a gap between two saturated subobjects.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

section

variable {C : Ac.{0}} [Abel C] {X Y Z : C} {a : C → ℝ}

theorem IsReading.rk_seq_full (h : IsReading a) (f : Mor X Y) {g : Mor Y Z}
    (hg : rkArrow a g = a Y) : rkArrow a (f ≫ₐ g) = rkArrow a f := by
  apply le_antisymm (h.rk_seq_le_left f g)
  obtain ⟨_, _, F, l, hF, rfl⟩ := h
  rw [rkArrow_read l hF] at hg
  rw [rkArrow_read l hF, rkArrow_read l hF, AF.map_seq]
  exact le_of_add_le_add_right (hg ▸ l.le_rk_seq_add (F.map f) (F.map g))

theorem IsReading.gap_epi (h : IsReading a) (f : Mor X Y) {g : Mor Y Z}
    (hg : g.Epic) : readGap a f.range g.ker = rkArrow a (f ≫ₐ g) := by
  rw [h.gap_rk, ← h.rk_epic_seq f.factor_epic, ← Mor.seq_assoc, f.factor_incl]
  obtain ⟨u, eu⟩ := hg.exists_desc g.ker.proj (by simp)
  obtain ⟨v, ev⟩ := g.ker.proj_epic.exists_desc g (by simp)
  apply le_antisymm
  · simpa [eu] using h.rk_seq_le_left (f ≫ₐ g) u
  · simpa [ev] using h.rk_seq_le_left (f ≫ₐ g.ker.proj) v

end

variable {R : Arith} {a : R.C → ℝ} {c : ℝ} {X : R.C} {A : R.Bundle}

theorem IsProbe.gap_sat_of_full (h : IsProbe a c) {d : Mor X A.obj}
    (hd : rkArrow a d = a X) (U : Sb A.obj) :
    readGap a (A.sat (A.fiber d.range)) U = readGap a d.range U := by
  have r := A.rational_fiber d.range
  have l := r.le_sat_iff.mpr le_rfl
  apply le_antisymm
  · refine (h.read.gap_triangle _ d.range _).trans ?_
    rw [readGap_of_ge a l, h.rkSub_sat r]
    have b : rk (A.fiber d.range) = R.rk d.range.obj := A.rank_fiber d.range
    rw [b, ← h.bundle, rkSub, h.read.rk_range, hd]
    linarith only [h.read.epic_le d.factor_epic]
  · simpa [readGap_of_le a l] using h.read.gap_triangle d.range (A.sat (A.fiber d.range)) U

variable {B : Ac} {F : AF B R.B}

/-- ArrowGauge probing X. -/
structure ArrowGauge (X : R.C) (A : R.Bundle) where
  size : ℝ
  u : A.Cut
  v : A.Cut
  ru : A.Rational u
  rv : A.Rational v
  read {a : R.C → ℝ} {c : ℝ} :
    IsProbe a c → a X = c * size - readGap a (A.sat u) (A.sat v)

theorem ArrowGauge.point (g : ArrowGauge X A) (x : Point R) :
    x X = g.size - x.spGap A g.u g.v := by
  simpa only [x.spGap_eq g.ru g.rv, one_mul] using g.read x.probe

open bip in
theorem _root_.OAI.NumberTheory.Langlands.AF.FormGenerates.gauge [IntervalAPI] (gen : F.FormGenerates false)
    (X : R.C) : ∃ b, Nonempty (ArrowGauge X (F.bundle b)) := by
  obtain ⟨X', u, xb, ue⟩ := R.cover' X
  have : IsBundle X' := ⟨xb⟩
  obtain ⟨b, U, _, bu, bu', i, _, t, si, te⟩ := gen.interval_bundle X'
  let p := t ≫ₐ u
  obtain ⟨b', V, _, bv, bv', j, _, q, sj, qe⟩ := gen.interval_bundle p.ker.obj
  let L := F.seq R.obj
  let D := F.bundle (bip b b')
  let d : Mor V D.obj := lift (q ≫ₐ p.ker.incl ≫ₐ i) j ≫ₐ (L.bipIso ..).inv
  let f : Mor D.obj (F.bundle b).obj := L.map fst
  have epi : f.Epic := Mor.Epic.of_seq (f := L.map inl) (by
    dsimp only [f]
    rw [← AF.map_seq, inl_fst, AF.map_aid]
    exact (IsoA.refl _).hom_epic)
  refine ⟨bip b b', ⟨R.rk U, _, _, D.rational_fiber d.range, D.rational_ker _ f, ?_⟩⟩
  intro a c h
  have d1 : d ≫ₐ f = q ≫ₐ p.ker.incl ≫ₐ i := by simp [d, f]
  have d2 : d ≫ₐ L.map snd = j := by simp [d]
  have full : rkArrow a d = a V := by
    refine le_antisymm (h.read.rk_le_src d) ?_
    simpa only [d2, h.rkArrow_short sj] using h.read.rk_seq_le_left d (L.map snd)
  rw [h.gap_sat_of_full full, Bundle.sat_ker, h.read.gap_epi d epi, d1, h.read.rk_epic_seq qe,
    h.read.rk_seq_full _ (h.rkArrow_short si), ← h.bundle, ← h.read.rk_add p.exact_ker (te.seq ue)]
  exact (add_sub_cancel_left _ _).symm

end OAI.NumberTheory.Langlands.FundamentalCurve
