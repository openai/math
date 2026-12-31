module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Based
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat

/-! Move a beam measurement through the functors. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith} {X : R.Bundle} {p q : X.Cut}

theorem IsReading.gap_change
    (m : AddMap R S) (Y : S.Bundle) (f : Mor (m.c X.obj) Y.obj) (i : f.IsIso)
    {a : S.C → ℝ} (r : IsReading a)
    {u v}
    (hp : X.Rational p) (hq : X.Rational q)
    (hu : ((m.bundle X).map Y f).push (m.g.sub p) = u)
    (hv : ((m.bundle X).map Y f).push (m.g.sub q) = v) :
    Y.Rational u ∧ Y.Rational v ∧
    readGap (fun Z => a (m.c Z)) (X.sat p) (X.sat q) =
      readGap a (Y.sat u) (Y.sat v) := by
  subst u; subst v
  change Y.Rational (((m.bundle X).map Y i.iso.hom).push _) ∧
    Y.Rational (((m.bundle X).map Y i.iso.hom).push _) ∧
    _ = readGap _ (Y.sat (((m.bundle X).map Y i.iso.hom).push _))
      (Y.sat (((m.bundle X).map Y i.iso.hom).push _))
  refine ⟨m.rational_cutVia Y _ hp, m.rational_cutVia Y _ hq, ?_⟩
  rw [← m.sub_satVia Y _ hp, ← m.sub_satVia Y _ hq, r.gap_iso, r.gap_precomp m.exactC.rightExact]

theorem IsReading.gap_pull_epic
    (Y : R.Bundle) (f : Mor Y.obj X.obj) (h : f.Epic)
    {a : R.C → ℝ} (r : IsReading a)
    {u v}
    (hp : X.Rational p) (hq : X.Rational q)
    (hu : (Y.map X f).pull p = u)
    (hv : (Y.map X f).pull q = v) :
    Y.Rational u ∧ Y.Rational v ∧
    readGap a (X.sat p) (X.sat q) = readGap a (Y.sat u) (Y.sat v) := by
  subst u; subst v
  refine ⟨hp.pull _ _, hq.pull _ _, ?_⟩
  have aux (T : Sb X.obj) : a (f.pull T).quot = a T.quot :=
    r.iso ((f.pull T).proj_epic.iso (h.seq T.proj_epic) (by rw [Mor.ker_seq, Sb.ker_proj, Sb.ker_proj]))
  rw [hp.sat_pull, hq.sat_pull, r.gap_eq, r.gap_eq, ← h.pull_sup, aux, aux]

end OAI.NumberTheory.Langlands.FundamentalCurve
