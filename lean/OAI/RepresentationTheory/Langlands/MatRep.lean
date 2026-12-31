module

public import OAI.NumberTheory.Langlands.FRepMatrix
public import OAI.NumberTheory.Langlands.FRep.FRepInductionBasic
import OAI.NumberTheory.Langlands.FRep.FRepOp

/-!
# Matrix models

Operations on matrix representations, commuting with scalar extension
(in particular reduction) and the corresponding operations of `FRep`.
-/

@[expose] public section
noncomputable section
namespace OAI.RepresentationTheory.Langlands

/-- A matrix representation over a commutative ring. -/
abbrev MatRep (R : Type) [CommRing R] (G : Type*) [Group G]
    (ι : Type) [Fintype ι] [DecidableEq ι] :=
  G →* Matrix ι ι R

namespace MatRep

open NumberTheory.Langlands

open Module
open scoped _root_.Matrix

variable {G : Type*} [Group G] {R S : Type} [CommRing R] [CommRing S]
  {k : Type} [Field k]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (M : MatRep R G ι)

/-- Extend scalars/reduce. -/
def map (f : R →+* S) : MatRep S G ι :=
  f.mapMatrix.toMonoidHom.comp M

lemma map_apply (f : R →+* S) (g) : M.map f g = (M g).map f := rfl

lemma map_map {T : Type} [CommRing T] (f : R →+* S) (f' : S →+* T) :
    (M.map f).map f' = M.map (f'.comp f) := rfl

abbrev rep (M : MatRep k G ι) : FRep k G := .ofMatrix M

/-- Twist by a character. -/
def twist (χ : G →* R) : MatRep R G ι where
  toFun g := χ g • M g
  map_one' := by simp
  map_mul' := by intro x y; rw [_root_.map_mul, _root_.map_mul, smul_mul_assoc, mul_smul_comm, mul_smul]

lemma twist_apply (χ) (g) : M.twist χ g = χ g • M g := rfl

lemma map_twist (χ) (f : R →+* S) :
    (M.twist χ).map f = (M.map f).twist (f.toMonoidHom.comp χ) := by
  ext; simp [twist_apply, map_apply]

lemma rep_twist (M : MatRep k G ι) (χ) :
    (M.twist χ).rep.Iso (M.rep.twist χ) := by
  refine ⟨.mkOf _ _ (LinearEquiv.refl k (ι → k)) fun g x => ?_⟩
  exact Matrix.smul_mulVec (χ g) (M g) x

/-- Dual (inverse transpose). -/
def dual : MatRep R G ι where
  toFun g := (M g⁻¹)ᵀ
  map_one' := by simp
  map_mul' := by simp

lemma dual_apply (g) : M.dual g = (M g⁻¹)ᵀ := rfl

lemma map_dual (f : R →+* S) : M.dual.map f = (M.map f).dual := rfl

lemma rep_dual (M : MatRep k G ι) : M.dual.rep.Iso M.rep.dual := by
  let b := FRep.ofMatrixBasis M
  apply FRep.iso_of_toMatrix (FRep.ofMatrixBasis M.dual) b.dualBasis
  rw [FRep.toMatrix_ofMatrixBasis]
  apply MonoidHom.ext
  intro g
  change (M g⁻¹)ᵀ = LinearMap.toMatrix _ _ (Module.Dual.transpose (M.rep.ρ g⁻¹))
  rw [LinearMap.toMatrix_transpose, ← FRep.toMatrix_apply, FRep.toMatrix_ofMatrixBasis]

/-- Character as one-dimensional representation. -/
def line (χ : G →* R) : MatRep R G Unit :=
  (1 : MatRep R G Unit).twist χ

lemma line_entry (χ : G →* R) (g) (i j) : line χ g i j = χ g := by
  simp [line, twist_apply]

lemma map_line (χ : G →* R) (f : R →+* S) :
    (line χ).map f = line (f.toMonoidHom.comp χ) := by
  ext; simp [map_apply, line_entry]

lemma rep_line (χ : G →* k) :
    (line χ).rep.Iso (FRep.line χ) := by
  refine ⟨.mkOf _ _ (LinearEquiv.piUnique k fun _ : Unit => k) fun g x => ?_⟩
  change (line χ g *ᵥ x) () = χ g * x ()
  simp [Matrix.mulVec, dotProduct, line_entry]


section Pi

variable {I : Type} [Fintype I] [DecidableEq I]
  {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (P : ∀ i, MatRep R G (κ i))

/-- Finite direct sum. -/
def pi : MatRep R G (Sigma κ) where
  toFun g := Matrix.blockDiagonal' fun i => P i g
  map_one' := by simp only [map_one]; exact Matrix.blockDiagonal'_one
  map_mul' := by intros; simp only [map_mul]; exact Matrix.blockDiagonal'_mul _ _

lemma pi_apply (g) : pi P g = Matrix.blockDiagonal' fun i => P i g := rfl

lemma pi_sub (g) (i) :
    (pi P g).submatrix (Sigma.mk i) (Sigma.mk i) = P i g := by
  ext; simp [pi_apply]

lemma pi_eq_iff (g g') : pi P g = pi P g' ↔ ∀ i, P i g = P i g' := by
  constructor
  · intro h i; rw [← pi_sub, ← pi_sub, h]
  · intro h; simp [pi_apply, h]

lemma map_pi (f : R →+* S) :
    (pi P).map f = pi fun i => (P i).map f :=
  MonoidHom.ext fun g => Matrix.blockDiagonal'_map (fun i => P i g) f (map_zero f)


lemma rep_pi (P : ∀ i, MatRep k G (κ i)) :
    (pi P).rep.Iso (FRep.pi fun i => (P i).rep) := by
  refine ⟨.mkOf _ _ (LinearEquiv.piCurry k fun i (_ : κ i) => k) fun g x => ?_⟩
  funext i j
  change (pi P g *ᵥ x) ⟨i,j⟩ = (P i g *ᵥ (fun u => x ⟨i,u⟩)) j
  simp [pi_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Matrix.blockDiagonal'_apply]

end Pi

section Ind

variable {G H : Type} [Group G] [Group H]
  (M : MatRep R H ι) {f : H →* G} (hf : Function.Injective f) (s : CosetSection f)
  [Fintype (G ⧸ f.range)] [DecidableEq (G ⧸ f.range)]

local notation "Q" => (G ⧸ f.range)

/-- Induced matrix, in coset coordinates. -/
def ind (hinj : Function.Injective f) (s : CosetSection f) :
    MatRep R G ((G ⧸ f.range) × ι) where
  toFun g := Matrix.of fun i j =>
    if i.1 = g • j.1 then M (s.cocycle g j.1) i.2 j.2 else 0
  map_one' := by
    ext ⟨a,i⟩ ⟨b,j⟩
    simp [s.cocycle_one hinj, Matrix.one_apply, ← ite_and]
  map_mul' := by
    intro g h
    ext ⟨a,i⟩ ⟨b,j⟩
    simp [Matrix.mul_apply, Fintype.sum_prod_type, s.cocycle_mul hinj, mul_smul]


lemma ind_apply (g i j) :
    M.ind hf s g i j =
      if i.1 = g • j.1 then M (s.cocycle g j.1) i.2 j.2 else 0 := rfl

lemma map_ind (a : R →+* S) :
    (M.ind hf s).map a = (M.map a).ind hf s := by
  ext; simp [ind_apply, map_apply, apply_ite a]

lemma rep_ind [f.range.FiniteIndex] (M : MatRep k H ι) :
    (M.ind hf s).rep.Iso (M.rep.ind f) := by
  apply FRep.Iso.symm
  refine ⟨.mkOf _ _ ((M.rep.indCoordsEquiv hf s).trans
    (LinearEquiv.curry k k Q ι).symm) fun g x => ?_⟩
  funext ⟨a,i⟩
  let y := M.rep.indCoords f s x
  change M.rep.indCoords f s ((M.rep.ind f).ρ g x) a i =
    (M.ind hf s g *ᵥ (fun j => y j.1 j.2)) (a,i)
  rw [FRep.indCoords_ρ']
  change (M (s.cocycle g (g⁻¹ • a)) *ᵥ y (g⁻¹ • a)) i = _
  have h (b : Q) : a = g • b ↔ b = g⁻¹ • a := by rw [eq_inv_smul_iff, eq_comm]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ind_apply, h]


local notation "zeroCoset" => ((1 : G) : Q)

lemma ind_sub (hs : s zeroCoset = 1) (a : H) :
    (M.ind hf s (f a)).submatrix (Prod.mk zeroCoset) (Prod.mk zeroCoset) = M a := by
  have ha : f a • zeroCoset = zeroCoset := by
    change ((f a * 1 : G) : Q) = _
    simpa using coset_mul_apply f 1 a
  have hb := s.mul_cocycle (f a) zeroCoset
  rw [ha, hs, one_mul, mul_one] at hb
  ext; simp only [Matrix.submatrix_apply, ind_apply, ha, hf hb, ite_true]

lemma ind_sub_zero (g : G) (hg : g ∉ f.range) :
    (M.ind hf s g).submatrix (Prod.mk zeroCoset) (Prod.mk zeroCoset) = 0 := by
  have ha : zeroCoset ≠ g • zeroCoset := by
    change zeroCoset ≠ ((g * 1 : G) : Q)
    simpa [QuotientGroup.eq] using hg
  ext; exact ite_eq_right ha

end Ind
end MatRep
end OAI.RepresentationTheory.Langlands
