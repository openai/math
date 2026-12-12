module

public import OAI.NumberTheory.Transcendence.Exponential.RR.FHeight
public import OAI.NumberTheory.Transcendence.MatrixApprox.Coords
import OAI.NumberTheory.Transcendence.Exponential.RR.SArithmetic
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv

/-!
# Attach sheet permutations to polynomial representatives
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.F

open Curves MatrixApprox Arith Matrix KaehlerDifferential
open Real (exp log)
open scoped Kronecker

open MvPolynomial

variable {D I ι : Type} (m : Equiv.Perm D) {Ω : Type} [Field Ω]

lemma attach_eq [DecidableEq D] (T : Matrix I I Ω) :
    attach m T = basisMap _ m ⊗ₖ T := by
  unfold attach
  congr 1
  ext i j
  simp [basisMap_apply, eq_comm]

variable {k : Type} [Field k] [Algebra k qbar]

def liftPoly (f : Matrix I I (MvPolynomial ι k)) :=
  basisMap _ m ⊗ₖ f.map (MvPolynomial.map (algebraMap k qbar))

def packetModel (f g : Matrix I I (MvPolynomial ι k)) : Model (D × I) ι :=
  ⟨liftPoly m f, liftPoly m.symm g⟩

variable {σ : k →+* Ω}

lemma liftPoly_eval (f : Matrix I I (MvPolynomial ι k))
    (w : Sol σ qbar) (x : ι → Ω) :
    (liftPoly m f).map (eval₂Hom w.toRingHom x) =
      basisMap _ m ⊗ₖ f.map (eval₂Hom σ x) := by
  rw [liftPoly, map_kronecker, basisMap_map]
  congr 1
  ext i j
  have : w.toRingHom.comp (algebraMap k qbar) = σ := RingHom.ext w.commutes
  simp [eval₂_map, this]

variable [Fintype I] {f g : Matrix I I (MvPolynomial ι k)}

lemma packetModel_rep [Fintype D] [DecidableEq I] (w : Sol σ qbar) (x : ι → Ω)
    (h : f.map (eval₂Hom σ x) * g.map (eval₂Hom σ x) = 1) :
    (packetModel m f g).Represents w.toRingHom x
      ((Coord.perm _ m).kronecker (.ofRightInv _ _ h)) :=
  ⟨liftPoly_eval .., liftPoly_eval ..⟩

variable [NumberField k] {d : ℕ} {B h P u : ℝ} {α : Type} [Fintype α]

lemma packetModel_light [Fintype ι]
    (e : Regime k α B h P) {K : Subfield qbar} (kK : ∀ x, algebraMap k qbar x ∈ K)
    (hu : u ≤ h) (hd : d ≤ u) (hi : Fintype.card ι ≤ u)
    (hf : Representative f d u) (hg : Representative g d u) :
    (packetModel m f g).Light K P d := by
  classical
  have hs : h^2 ≤ √P := (pow_le_pow_right₀ e.one (by decide : 2 ≤ 4)).trans e.sqrt_precision
  have hs' : u ≤ √P := hu.trans ((le_self_pow₀ e.one (by decide : 2 ≠ 0)).trans hs)
  suffices ∀ (m : Equiv.Perm D) (f : Matrix I I (MvPolynomial ι k)),
      Representative f d u → PolySize K d (√P) (liftPoly m f) from
    ⟨this _ _ hf, this _ _ hg, hd.trans hs', hi.trans hs'⟩
  intro m f hf
  obtain ⟨fee,c,b⟩ := CapFee.number (by
      apply (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
        finiteRange_mvCoeff (f i j)).subset
      rintro _ ⟨⟨i,j,t⟩,rfl⟩
      exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,⟨t,rfl⟩⟩⟩)
    e.degree (hf.height.trans hu) (algebraMap k qbar)
  have lift (i j : D × I) : liftPoly m f i j =
      if i.1 = m j.1 then MvPolynomial.map (algebraMap k qbar) (f i.2 j.2) else 0 := by
    simp [liftPoly, Matrix.kroneckerMap_apply, basisMap_apply]
  constructor
  · intro i j t
    rw [lift]
    split
    · rw [coeff_map]; exact kK _
    · simp
  · apply (S.Fee.sized (show S.Fee fee (√P) from ⟨(c.mono hs).budget, (c.mono hs).cap⟩))
    rintro v ⟨i,j,t⟩
    dsimp only
    rw [lift]
    split
    · rw [coeff_map]; exact b v (i.2,j.2,t)
    · simp [Real.exp_nonneg]
  · intro i j
    rw [lift]
    split
    · rw [totalDegree_map_of_injective (algebraMap k qbar).injective]
      exact hf.degree ..
    · simp

end OAI.NumberTheory.Transcendence.Exponential.RR.F
