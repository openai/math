module

public import OAI.NumberTheory.Langlands.AG.Limits
public import OAI.NumberTheory.Langlands.AG.QC.Line.BaseChange
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile
public import OAI.NumberTheory.Langlands.LatticeModifications.Dimension
public import OAI.NumberTheory.Langlands.AG.FlagB.Grade
public import OAI.NumberTheory.Langlands.AG.ProjSpaceBasic
public import OAI.NumberTheory.Langlands.AG.QC.Line.Mul
public import OAI.NumberTheory.Langlands.AG.QC.Exterior
public import OAI.NumberTheory.Langlands.AG.Coin
public import OAI.NumberTheory.Langlands.AG.SpaceBaseChange
public import OAI.NumberTheory.Langlands.AG.QC.BaseChange

/-!
# Bare and decorated flag targets

`Mosaic.velvet` is the product flag space; `Profile.castSpace` adds the auxiliary projectives.
Points are definitionally tuples of flags / quotient points. All are defined
without perfection, over an arbitrary base. We also define the panel lines,
whose signs are important.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG CategoryTheory

variable {n : ℕ} {E : Type} {w : List (Step n E)} {k : Type} [CommRing k]

open Space

namespace Rialto

variable (X : Space k)
  (F : CommAlgCat.{0} k → Type) (e : ∀ A, F A ≃ X A)

def viaPoints : Space k where
  obj := F
  map φ x := (e _).symm (X.map φ (e _ x))
  map_id x := by simp
  map_comp φ ψ x := by simp

def viaIso : viaPoints X F e ≅ X where
  hom :=
    { app := fun x => e _ x
      naturality := fun φ x => (e _).apply_symm_apply _ }
  inv :=
    { app := fun x => (e _).symm x
      naturality := by intro A B φ x; simp [viaPoints] }
  hom_inv_id := by ext A x; exact (e A).symm_apply_apply _
  inv_hom_id := by ext A x; exact (e A).apply_symm_apply _

abbrev warpBundle (k : Type) [CommRing k] (d : ℕ) := QC.column (pt k) (Fin d)

lemma rank_warpBundle (k : Type) [CommRing k] (d : ℕ) : (warpBundle k d).HasRank d := by
  simpa using QC.hasRank_column (pt k) (Fin d)

end Rialto

open Rialto
namespace Polygon

variable (b : Polygon w) (k : Type) [CommRing k]

def patch : Space k :=
  viaPoints (FlagB (warpBundle k n) b.wt) (fun A => FlagPoint A (Fin n → A) b.wt)
    fun _ => ⟨fun x => ⟨(), x⟩, fun x => x.2, fun _ => rfl, fun _ => rfl⟩

def patchIso : b.patch k ≅ FlagB (warpBundle k n) b.wt :=
  viaIso ..

def patchDet (i : b.Edge) : QC.Line (b.patch k) :=
  (FlagB.hasRank_Gr _ b.wt i).det.pull (b.patchIso k).hom

end Polygon

namespace Mosaic

variable (a : Mosaic w) (k : Type) [CommRing k]

/-- The product of bare polygon flag spaces. -/
def velvet : Space k := Space.pi fun b : a.Block => b.val.patch k

def toPatch (b : a.Block) : a.velvet k ⟶ b.val.patch k :=
  Space.pi.π _ b

def velvetDet (b : a.Block) (i : b.val.Edge) : QC.Line (a.velvet k) :=
  (b.val.patchDet k i).pull (a.toPatch k b)

/-- The step tint line. Sign is `+` on down steps in *local* polygon orientation. -/
def ruff (j : Fin w.length) : QC.Line (a.velvet k) :=
  let x := a.activeEquiv.symm j
  let l := a.velvetDet k x.1 x.2.val
  if (x.1.val.step x.2.val).down then l else l.dual

lemma ruff_edge (b : a.Block) (i : b.val.Edge) (hi : b.val.Active i) :
    a.ruff k (b.val.edge i) =
      if (b.val.step i).down then a.velvetDet k b i else (a.velvetDet k b i).dual := by
  rw [ruff, show b.val.edge i = a.activeEquiv ⟨b, i, hi⟩ from rfl, Equiv.symm_apply_apply]

end Mosaic

namespace Profile

variable (P : Profile n E) (a : Mosaic P.word) (k : Type) [CommRing k]

def sash (i : P.Aux) : Space k :=
  viaPoints (ProjB (warpBundle k (P.dim i + 1)))
    (fun A => QuotientPoint A (Fin (P.dim i + 1) → A) 1)
    fun _ => ⟨fun x => ⟨(), x⟩, fun x => x.pt, fun _ => rfl, fun _ => rfl⟩

def sashIso (i : P.Aux) : P.sash k i ≅ ProjB (warpBundle k (P.dim i + 1)) :=
  viaIso ..

def trimDress := Space.pi (P.sash k)

def sashLine (i : P.Aux) : QC.Line (P.trimDress k) :=
  (ProjB.O1 _).pull (Space.pi.π _ i ≫ (P.sashIso k i).hom)

def castSpace := a.velvet k ×ₛ P.trimDress k

def castVelvet : P.castSpace a k ⟶ a.velvet k := prod.fst

def castDress : P.castSpace a k ⟶ P.trimDress k := prod.snd

/-- Width line; sign adjustment from `ruff` depends on *global* step orientation
(compare `Center.lining`). -/
def castLine : P.Panel → QC.Line (P.castSpace a k)
  | .inl i =>
    let l := a.ruff k i
    (if (P.word.get i).down then l.dual else l).pull (P.castVelvet a k)
  | .inr i => (P.sashLine k i).pull (P.castDress a k)

def castDim : ℕ := a.dim + ∑ i, P.dim i

end Profile

section baseChange
variable {l : Type} [CommRing l] (σ : k →+* l)

namespace Mosaic

variable (a : Mosaic w)

lemma velvet_bc : (a.velvet k).baseChange σ = a.velvet l := rfl

lemma ruff_bc (i) : (a.ruff k i).baseChange σ = a.ruff l i := by
  unfold ruff
  dsimp only
  split <;> rfl

end Mosaic
namespace Profile

variable (P : Profile n E) (a : Mosaic P.word)

lemma castSpace_bc : (P.castSpace a k).baseChange σ = P.castSpace a l := rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma castLine_bc (i) : (P.castLine a k i).baseChange σ = P.castLine a l i := by
  cases i with
  | inl i =>
    simp only [castLine, ← a.ruff_bc σ]
    split <;> rfl
  | inr i => rfl

end Profile
end baseChange

end OAI.NumberTheory.Langlands.LatticeModifications
