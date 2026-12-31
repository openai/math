module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shutter
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ports
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterGrain
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Annual snapshots under scalar
Work directly with annual port values (no through-fog stability needed).

* Length bounded by ordinary cost of the ambient.
* Defect (length less rank) of any scalar bounded by the cost in the
  *same* ambient after replacing depth by that scalar. This is just
  equality of kernel and cokernel lengths used on a subquotient.
* Actual snapshot correspondence of scalar with itself.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

namespace Film

variable (p : Film) (c : Scalar p.C)

lemma rank_incl {X Y : p.Short.C} (f : Mor X Y) :
    (len p.Short.C).rk f = p.factor * (len p.C).rk (p.incl.map f) := by
  conv => rhs; rw [← f.factor_incl, AF.map_seq]
  have i : (p.incl.map f.factor).Epic := f.factor_epic
  have j : (p.incl.map f.range.incl).Monic := f.range.incl_monic
  rw [Length.rk_epic_seq _ i, Length.rk_monic _ j]
  rfl

abbrev reimage : Film := { p with τ := c }

lemma cost_reimage (X : p.C) :
    (p.reimage c).ν X = p.factor * (len p.C X - (len p.C).rk (c.app X)) :=
  Film.cost (p.reimage c) X

end Film

namespace Port

variable {p : Film} (a : Port p)

lemma len_value_le : len p.Short.C a.value ≤ p.ν a.X :=
  (p.epic a.quotient_epic).trans (p.monic a.hi.incl_monic)

lemma epic_proj : a.proj.Epic :=
  a.quotient_epic.seq (Sb.proj_epic _)

variable (c : Scalar p.C)

def glint : Mor a.value a.value :=
  p.clear.liftMor (c.app (p.incl a.value))

lemma incl_glint : p.incl.map (a.glint c) = c.app (p.incl a.value) := rfl

lemma defect_glint_le :
    len p.Short.C a.value - (len p.Short.C).rk (a.glint c) ≤ (p.reimage c).ν a.X := by
  rw [p.rank_incl, incl_glint, p.length, ← mul_sub, ← p.cost_reimage]
  exact ((p.reimage c).epic a.epic_proj).trans ((p.reimage c).monic a.hi.incl_monic)

lemma glint_square :
    a.low a (c.app a.X) ≫ₐ a.glint c = a.high a (c.app a.X) := by
  let f := c.app a.X
  have s := a.lr a (c.app a.X)
  let u : Mor a.hi.obj a.hi.obj := c.app _
  let v : Mor (p.incl a.value) (p.incl a.value) := c.app _
  have t : a.l a f ≫ₐ u = a.r a f := by
    have e : a.hi.incl ≫ₐ f = u ≫ₐ a.hi.incl := c.natural _
    rw [← a.hi.incl_monic.cancel, Mor.seq_assoc, ← e]
    exact s
  change p.incl.map (a.low a f) ≫ₐ v = p.incl.map (a.high a f)
  have e : a.proj ≫ₐ v = u ≫ₐ a.proj := c.natural _
  rw [← (a.ascend_epic a f).cancel, ← Mor.seq_assoc, a.ascend_low, a.ascend_high,
    Mor.seq_assoc, e, ← Mor.seq_assoc, t]

lemma low_epic_scalar : (a.low a (c.app a.X)).Epic := by
  have h : (a.l a (c.app a.X)).Epic := by
    rw [Mor.epic_iff_range]
    refine top_unique (le_trans ?_ (a.l_range a (c.app a.X)))
    rw [← Mor.push_le_iff, Mor.push_top]
    have e : a.hi.incl ≫ₐ c.app _ = c.app _ ≫ₐ a.hi.incl := c.natural _
    rw [e]
    exact le_trans (Mor.range_seq_le ..) a.hi.range_incl.le
  change (p.incl.map (a.low a (c.app a.X))).Epic
  have s := h.seq a.epic_proj
  rw [← a.ascend_low] at s
  exact s.of_seq

end Port
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
