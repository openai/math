module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicDefs
import OAI.NumberTheory.Langlands.LatticeModifications.Dimension

/-!
# Center shapes

Polygon-return center, before any marker-incidence refinements.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

variable {R : Roster}

/-- A unary shape equipped with a positive-dimensional mosaic.
Centers prescribe exact return on each polygon. -/
structure Center (S : Shape R) where
  i : R.I
  eq (j) : j = i
  a : Mosaic (S.profile i).word
  pos : 0 < a.dim

class NoAux (S : Shape R) : Prop where
  empty (j : R.I) : IsEmpty (S.profile j).Aux

namespace Center

variable {S : Shape R} (c : S.Center)
include c

abbrev profile : Profile R.n R.E := S.profile c.i

abbrev unique : Unique R.I := ⟨⟨c.i⟩,c.eq⟩

section
variable [NoAux S]

lemma bare' (j : R.I) : IsEmpty (S.profile j).Aux := c.eq j ▸ NoAux.empty _

lemma bare : IsEmpty (S.profile c.i).Aux := c.bare' _

lemma isEmpty_aux : IsEmpty S.Aux := ⟨fun j => (c.bare' j.1).false j.2⟩

end

lemma rankOne : S.RankOne := by
  intro j s hs
  cases c.eq j
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hs
  exact c.a.rank i

def tileDim : ℕ := c.a.dim + ∑ a, c.profile.dim a

lemma dim_split : S.dim = c.a.dim + c.tileDim := by
  let := c.unique
  rw [Shape.dim,Fintype.sum_unique,tileDim,← add_assoc,← two_mul,c.a.dim_twice]
  change ∑ i : (S.profile c.i).Panel, _ = _
  rw [Fintype.sum_sum_type]
  refine congrArg (_+·) (Finset.sum_congr rfl fun i _ => c.profile.panelDim_inr i)

lemma dim [NoAux S] : S.dim = 2 * c.a.dim := by
  let := c.bare
  rw [c.dim_split,tileDim,Fintype.sum_empty,add_zero,two_mul]

lemma dim_pos : 0 < S.dim := c.dim_split ▸ add_pos_of_pos_of_nonneg c.pos (Nat.zero_le _)

/-- Package into all slots. -/
def unary {f : R.I → Sort*} (x : f c.i) (j : R.I) : f j := c.eq j ▸ x

lemma unary_i {f : R.I → Sort*} (x : f c.i) : c.unary x c.i = x := rfl

lemma ext {f : R.I → Sort*} {x y : ∀ j, f j} (e : x c.i = y c.i) : x = y :=
  funext fun j => c.eq j ▸ e

lemma unary_eq {f : R.I → Sort*} (x : ∀ j, f j) : c.unary (x c.i) = x :=
  c.ext rfl

end Center
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
