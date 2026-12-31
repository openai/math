module

import OAI.NumberTheory.Langlands.WD.WDEuler
import OAI.NumberTheory.Langlands.WD.FssBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Families
public import OAI.NumberTheory.Langlands.FRep.GlobalAPI
public import OAI.NumberTheory.Langlands.Compatibility
import OAI.NumberTheory.Langlands.FamilyStatement
import OAI.NumberTheory.Langlands.WD.WDFactorsMap
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.FRep.RootsMap
import OAI.NumberTheory.Langlands.WD.MapBasic
import OAI.NumberTheory.Langlands.WD.MapFss

/-!
# One-place comparison and good companions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Exact

open FRep _root_.Polynomial _root_.Filter WeilDegree
local notation "Q" => AlgClosure ℚ

variable {F : Type} [Field F] [NumberField F]

/-- Arithmetic WD polynomial, even at coefficient primes. -/
def poly [LocalWDData] {p : ℕ} [Fact p.Prime] (X : FRep (QpBar p) (AbsGal F)) (v : FinPlace F) :
    (QpBar p)[X] :=
  (X.wd v).r.charpoly (frob _)

variable [PeriodRings] [LocalWDData]

structure InPosition (a : TraceMember F) (v : FinPlace F) (M : WD Q (LocalWeil v.Comp)) :
    Prop where
  geometric : a.X.Geometric
  iso : (M.map a.ι).Iso (a.X.wd v)
  fss : (a.X.wd v).Fss
  unramified : (a.X.wd v).Unramified ↔ M.Unramified
  polynomial : (M.r.charpoly (frob _)).map a.ι = poly a.X v
  away (h : v.p.val ≠ a.p) :
    (M.Unramified ↔ a.X.UnramifiedAt v) ∧
      (M.Unramified → poly a.X v = a.X.charpoly v.aFrob)

def LocalComparison (a b : TraceMember F) : Prop :=
  ∀ v, ∃ M, M.Fss ∧ InPosition a v M ∧ InPosition b v M

structure Positions : Prop where
  compare {F : Type} [Field F] [NumberField F] (a b : TraceMember F) :
    a.X.Arithmetic a.ι → a.Agrees b → LocalComparison a b

  arithmetic {F : Type} [Field F] [NumberField F] (a : TraceMember F) :
    a.X.Geometric → a.X.Arithmetic a.ι

private theorem inPosition [LocalWDTheory] (a : TraceMember F) {v : FinPlace F}
    {M : WD Q (LocalWeil v.Comp)}
    (hg : a.X.Geometric) (hf : M.Fss) (e : (M.map a.ι).Iso (a.X.wd v)) :
    InPosition a v M := by
  have u := e.unramified_iff.symm.trans (M.unramified_map _)
  refine ⟨hg,e, e.fss_iff.mp ((WD.fss_map_iff _ _).mpr hf),u,?_,?_⟩
  · rw [poly, ← e.r.charpoly]
    exact (M.r.charpoly_map _ _).symm
  · intro h
    have r := u.symm.trans (hg.wd_unramified_iff h)
    refine ⟨r,fun s => ?_⟩
    rw [poly, charpoly_eq, hg.wd_roots_frob ⟨h,r.mp s⟩, a.X.charpoly_eq]
    rfl

theorem positions [LocalWDTheory] [CompanionsCompatibility]
    (th : ExactLocalCompatibilityPlus) :
    Positions where
  arithmetic a := (th.comparison.criterion a).mp
  compare a b h m v := by
    have g := (th.comparison.criterion a).mpr h
    obtain ⟨_,_,c⟩ := th.comparison.main a g
    obtain ⟨X,t⟩ := Family.shared c v
    have e := t c.self
    have hf := ((th.enhancement _ g a.ok.semisimple).model _ v _ e).1 (frob _)
    exact ⟨_,hf,inPosition _ g hf e,inPosition _ (c.geometric m) hf (t m)⟩

/-- In particular covers good companions. -/
theorem Positions.companions (h : Positions) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {Y : FRep (QpBar q) (AbsGal F)}
    {j : Q →+* QpBar p} {k : Q →+* QpBar q}
    (c : X.Companions j Y k) :
    LocalComparison (F := F) ⟨p,X,j,c.left.1,c.left.2,c.ss⟩ ⟨q,Y,k,c.right.1,c.right.2,c.ss'⟩ := by
  refine h.compare _ _ (h.arithmetic _ c.left) ?_
  change X.SameTrace j Y k
  filter_upwards [degreeOne_le_cofinite c.roots] with v hv
  obtain ⟨r,x,y⟩ := hv
  unfold aFrobRoots at x y
  exact ⟨r.sum, by simp [aFrobTrace,map_multiset_sum,x], by simp [aFrobTrace,map_multiset_sum,y]⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Exact
