module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Patch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# A cutoff class for cokernels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith
open scoped Ac

/-- A subquotient-closed predicate on coherent objects, forcing rank zero. -/
structure Frost (R : Arith) where
  mem : R.C → Prop
  epi {X Y} {f : Mor X Y} : f.Epic → mem X → mem Y
  mono {X Y} {f : Mor X Y} : f.Monic → mem Y → mem X
  nil {X} : mem X → R.rk X = 0

namespace Frost

variable {R : Arith} {X Y Z : R.C}

def Stops (c : Frost R) (f : Mor X Y) := c.mem f.range.quot

variable {c : Frost R}
lemma Stops.quot {f : Mor X Y} (h : c.Stops f) {g : Mor Y Z}
    (k : g.Epic) (z : f ≫ₐ g = 0) : c.mem Z := by
  rw [← f.exact_range.seq_desc f.range.proj_epic _ z] at k
  exact c.epi (.of_seq k) h

lemma Stops.go {X' Y' : R.C} {f : Mor X Y} {f' : Mor X' Y'} (h : c.Stops f)
    {i : Mor X X'} {j : Mor Y Y'} (p : Patch i j f f') (e : j.Epic) :
    c.Stops f' :=
  h.quot (e.seq f'.range.proj_epic) (by
    rw [← Mor.seq_assoc,p,Mor.seq_assoc,f'.exact_range.seq_eq_zero,Mor.seq_zero])

lemma stops_of_exact {f : Mor X Y} {g : Mor Y Z} (k : ExactA f g) (e : g.Epic)
    (h : c.mem Z) : c.Stops f := by
  have a := k.seq_desc e _ f.exact_range.seq_eq_zero
  exact c.epi (.of_seq (a.symm ▸ f.range.proj_epic)) h
variable {A B : R.Bundle}

lemma Stops.iso {f : Mor A.obj B.obj} (h : c.Stops f) (r : A.rank = B.rank) :
    (A.map B f).IsIso := by
  have p := (len _).rk_add (R.exact.map_exact f.exact_range)
  rw [(len _).rk_epic (R.exact.map_epic f.range.proj_epic)] at p
  change (len _).rk _ + R.rk _ = _ at p
  rw [c.nil h,add_zero] at p
  have e := (len_faithful _).epic_of_rk p
  rw [A.rank_eq_rk,B.rank_eq_rk] at r
  exact A.iso.inv_isIso.seq (((len_faithful _).monic_of_rk (p.trans r.symm)).isIso e |>.seq
    B.iso.hom_isIso)

lemma Stops.monic {f : Mor A.obj B.obj} (h : c.Stops f) (r : A.rank = B.rank) :
    f.Monic := (A.monic_map_iff B f).mp (h.iso r).monic
/-- Stop on the middle implies stop on the left, provided bundles of
equal rank at the right. -/
lemma Stops.left {U V : R.C} {f : Mor U V} {g : Mor X Y} {k : Mor A.obj B.obj}
    {i : Mor U X} {j : Mor V Y} {a : Mor X A.obj} {b : Mor Y B.obj}
    (h : c.Stops g) (p : Patch i j f g) (q : Patch a b g k)
    (s : ShortExactA i a) (t : ShortExactA j b) (r : A.rank = B.rank) :
    c.Stops f := by
  have m := (h.go q t.epic).monic r
  have z : f ≫ₐ j ≫ₐ g.range.proj = 0 := by
    rw [← Mor.seq_assoc,p,Mor.seq_assoc,g.exact_range.seq_eq_zero,Mor.seq_zero]
  let l := f.exact_range.desc f.range.proj_epic _ z
  refine c.mono (f := l) (Mor.monic_iff.mpr ?_) h
  intro u w
  obtain ⟨v,rfl⟩ := f.range.proj_epic u
  rw [← Mor.seq_apply,ExactA.seq_desc,Mor.seq_apply] at w
  obtain ⟨x,bx⟩ := (g.exact_range _).mp w
  have y : a x = 0 := by
    apply m
    rw [← Mor.seq_apply,← q,Mor.seq_apply,bx,← Mor.seq_apply,t.exact.seq_eq_zero]
    simp
  obtain ⟨d,rfl⟩ := (s.exact _).mp y
  exact (f.exact_range _).mpr ⟨d,t.monic (by rw [← Mor.seq_apply,p,Mor.seq_apply,bx])⟩

end Frost
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
