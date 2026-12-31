module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Drum
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Sleeve
import OAI.NumberTheory.Langlands.GradeBasic

/-!
# Reading off the flag cells from graded output
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable {ι : Type} [Fintype ι] [LinearOrder ι] {X Y : C}
variable {d : Drum S ι X Y}

/-- Indexing the cells in flag order. -/
structure Scroll (d : Drum S ι X Y) where
  n : ℕ
  F : FlagChain (Sb X) n
  k : Fin n ≃ ι
  lo (i) : (d.g.cut (k i)).ker = F.lo i
  hi (i) : (d.g.cut (k i)).dom = F.hi i

namespace Scroll

abbrev wrap (a : Scroll d) : Sleeve S X := .mk d.s a.n a.F

section
variable (d) {n : ℕ} (e : Fin n ≃o ι)

def cut (i : Fin (n+1)) : Sb X :=
  (Finset.univ.filter fun j => (e.symm j).val < i.val).sup fun j => (d.g.cut j).dom

def indexed (e : Fin n ≃o ι) : Scroll d where
  n := n
  F := {
    cut := cut d e
    mono := fun _ _ le => Finset.sup_mono (by
      intro k
      simpa using fun h => Nat.lt_of_lt_of_le h le)
    cut_zero := by simp [cut]
    cut_last := by simp [cut,d.g.total]
  }
  k := e
  lo i := by
    change (d.g.cut (e i)).ker = cut d e i.castSucc
    rw [d.g.ker]
    simp [cut, e.symm_apply_lt]
  hi i := by
    change (d.g.cut (e i)).dom = cut d e i.succ
    unfold cut
    refine le_antisymm (Finset.le_sup (f := fun j => (d.g.cut j).dom)
      (b := e i) (by simp)) (Finset.sup_le ?_)
    intro j hj
    have : e.symm j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2
    exact d.g.dom_mono (by simpa using e.monotone this)

def regular : Scroll d := indexed d (Fintype.orderIsoFinOfCardEq ι rfl)

end

variable (a : Scroll d)

def spot (i : Fin a.n) (x : d.waist (a.k i)) : a.F.Cell i :=
  ⟨(d.g.cut (a.k i)).pull x.val,
    (a.lo i).ge.trans ((d.g.cut _).flip.mulVal_le_push _),
    ((d.g.cut _).flip.push_le_range _).trans (a.hi i).le⟩

def slip (i : Fin a.n) : d.waist (a.k i) ≃o a.F.Cell i :=
  have r (x y) : a.spot i x ≤ a.spot i y ↔ x ≤ y :=
    Belt.le (d.g.mulVal _) (d.g.range _) _ _
  have onto : Function.Surjective (a.spot i) := by
    intro x
    obtain ⟨y,h⟩ := Belt.onto (d.g.range _) x.val
      ((a.lo i).le.trans x.lower) (x.upper.trans (a.hi i).ge)
    exact ⟨y,RankIcc.ext h⟩
  {
    toEquiv := Equiv.ofBijective _ ⟨fun _ _ h =>
      ((r _ _).mp h.le).antisymm ((r _ _).mp h.ge), onto⟩
    map_rel_iff' := r _ _
  }

lemma stamp (i x) : (a.slip i x).val = (d.g.cut (a.k i)).pull x.val := rfl

variable [Measured C]

lemma size (i x) : rk (a.slip i x) = rk x := by
  rw [RankIcc.rk_eq,a.stamp, ← Belt.size (d.g.mulVal _) (d.g.range _) x,a.lo]

lemma mass (i) : a.F.mass i = rk (d.block (a.k i)) := by
  simpa only [map_top,a.F.rk_top_cell,Belt.ranks] using! a.size i ⊤

end Scroll

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
