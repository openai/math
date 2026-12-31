module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Easel
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.BoreBase
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ink

/-!
# Enlarging a bare frame
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open PIT Supply Emission Filter
open scoped Ac
variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T}

namespace Frame

variable (F : Frame P) (b : Boosts P)

/-- A bare frame has gesso form. -/
abbrev gesso : Gesso I P.F where
  U := P.U
  H i := (P.v.lamp i).H
  test := F.book.test
  seed := F.seed
  live := F.live
  obj := F.obj
  map := F.amap
  stroke := F.stroke

abbrev studio : Studio P.F := F.gesso.studio

/-- Bore enlarged edges and readings in easel form. -/
abbrev easel : Easel F.gesso where
  H i := (b i).H
  via i := (b i).push
  scales i := (b i).scales
  edge x y := Edge b (F.grain x) (F.grain y)
  inc := F.enter b
  stroke e p := e.stroke p.val.box

/-- Bore enlargement stamp. -/
abbrev bore : Stamp F.studio := (F.easel b).stamp

theorem good (a : P.Valid) (h : F.Sound) : (F.bore b).Good 1 := by
  refine (F.easel b).good (fun x p l => h.bounded x p l) ⟨?_,?_⟩
  · intro x y e p _ _
    exact Eventually.of_forall fun i => (of_stroke F b e p i).symm
  · intro x y e p q f _ _ _ _
    exact (stroke_natural F a h e f).mono fun _ => Eq.symm

end Frame

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
