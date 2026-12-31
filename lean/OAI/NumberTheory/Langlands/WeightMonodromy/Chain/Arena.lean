module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Redeem
import OAI.NumberTheory.Langlands.Tensor.BasicOps

/-!
# Poly extension arena for the seam bound
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set
open Bose
open scoped RealInnerProductSpace

open Tensor

variable {A K : Type} [Field K] [CommRing A] [Algebra K A]

abbrev Arena (A : Type) [CommRing A] := Polynomial (Polynomial A)

namespace Arena

def L : Arena A := Polynomial.C Polynomial.X
def R : Arena A := Polynomial.X
def Z (J : Job) : Arena A := L * R ^ J.m

def embed (K : Type) [Field K] [Algebra K A] : A →ₐ[K] Arena A :=
  Polynomial.CAlgHom.comp Polynomial.CAlgHom

def proj₁ : Polynomial A →ₐ[K] A where
  __ := Polynomial.constantCoeff
  commutes' := by simp [Polynomial.algebraMap_apply]

def proj (K : Type) [Field K] [Algebra K A] : Arena A →ₐ[K] A :=
  proj₁.comp proj₁

variable (K)

@[simp] lemma proj_embed (x : A) : proj K (embed K x) = x := by
  change Polynomial.constantCoeff (Polynomial.constantCoeff (Polynomial.C (Polynomial.C x))) = x
  simp

@[simp] lemma proj_L : proj K (L : Arena A) = 0 := by simp [proj,proj₁,L]
@[simp] lemma proj_R : proj K (R : Arena A) = 0 := by simp [proj,proj₁,R]
@[simp] lemma proj_Z (J : Job) : proj K (Z J : Arena A) = 0 := by simp [Z]

end Arena

namespace Stencil

variable {J : Job} (P : Stencil J)

variable {P}

namespace Rig

variable (g : Rig P)

variable (b : ℝ) (p : Price Space K)

def books : Sheet Space (Arena A) :=
  g.book b J.left Arena.L * g.book b J.right Arena.R

def loot : Sheet Space (Arena A) := g.prize b (Arena.Z J)

def roots (w : Back Space K A) : Back Space K (Arena A) :=
  Pen.extend (Pen.extend w 0 (g.rootScore b)) 0 (g.rootScore b)

/-- Pressure of ordinary coupons. -/
def ordinary (s) :=
  p.cost (Pressure.sheet 0 (g.site s) (g.rootScore b) (g.basic b s))

def winsL :=
  p.cost (Pressure.sheet 0 (g.site J.left) (g.rootScore b) (g.paidL b))

def winsR :=
  p.cost (Pressure.sheet 0 (g.site J.right) (g.rootScore b) (g.paidR b))

variable {p} {τ : Tariff K} (hp : p.SheetLaw τ)
include hp

/-- At start we augment by two poly experiments, with additive costs. -/
lemma open_cost (w : Back Space K A) (u : Sheet Space A) :
    p.cost ((g.roots b w).applyTo (u.map (Arena.embed K) * g.books b)) =
      p.cost (w.applyTo u) + g.ordinary b p J.left + g.ordinary b p J.right := by
  have eu : u.map (Arena.embed K) = (u.map Polynomial.C).map Polynomial.C :=
    (u.map_map Polynomial.C Polynomial.C).symm
  rw [eu, books, ← mul_assoc,book,book,Arena.L, Arena.R, ← Pen.map_legs,
    ← Sheet.map_mul_hom, roots, Pen.factor,Pen.factor,hp.mul,hp.mul]
  rfl


variable {b}

/-- If we obtain the prize coupons at the end, the ordinary pressures
are replaced by scored pressures, and we can at the same time project
other probes. -/
lemma close_cost (hb : 0 < b) (w : Back Space K A) (v : Sheet Space (Arena A)) :
    p.cost (w.applyTo (v.map (Arena.proj K))) + g.winsL b p + g.winsR b p ≤
      p.cost ((g.roots b w).applyTo (v * (g.books b * g.loot b))) := by
  have ev : v.map (Arena.proj K) =
      (v.map Polynomial.constantCoeff).map Polynomial.constantCoeff :=
    (v.map_map Polynomial.constantCoeff Polynomial.constantCoeff).symm
  apply le_trans _ (((SlotBox.refl v).mul (g.redeem hb Arena.L Arena.R)).apply_le hp _)
  rw [ev,← mul_assoc, roots, bookL,bookR, Arena.L,Arena.R]
  apply le_trans _ (Pen.face _ _ _ _ hp _ _)
  rw [Sheet.map_mul_hom,Pen.map_legs,
    show Polynomial.constantCoeff (Polynomial.C (Polynomial.X : Polynomial A)) = Polynomial.X by simp]
  exact add_le_add (Pen.face _ _ _ _ hp _ _) le_rfl

end Rig
end Stencil
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
