module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import OAI.NumberTheory.Transcendence.MixedTate.AV.LatticeQ
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Linear
public import OAI.NumberTheory.Transcendence.Geo.Proj.Vector
public import OAI.NumberTheory.Transcendence.MixedTate.AV.LieMap
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Darboux

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open AlgebraicGeometry Matrix CategoryTheory Exponential.Siegel
open scoped Matrix.Norms.Elementwise

variable {S : Scheme.{0}} {A : AGp S} {s : S.pt ℂ} {g : ℕ}

namespace AGp.Mark

/-! ## Lie coordinates from matching complex structures -/

variable (m : A.Mark s (Idx g)) {τ : Mat g} (h : IsSiegel τ) (hJ : m.J = C τ)

/-- Lie coordinates associated to a matching marking and Siegel parameter. -/
def lie : (Fin g → ℂ) ≃ₗ[ℂ] A.Lie s :=
  let e := h.WEquiv.symm.toLinearEquiv.trans m.real
  { e with map_smul' := linear_of_map_I e.toLinearMap (by
      intro x
      obtain ⟨v, rfl⟩ := h.WEquiv.surjective x
      change m.real (h.WEquiv.symm _) = _ • m.real (h.WEquiv.symm _)
      rw [← h.WEquiv_C, h.WEquiv.symm_apply_apply, h.WEquiv.symm_apply_apply, ← hJ, i]) }

lemma lie_apply (z) :
    m.lie h hJ z = m.real (h.WEquiv.symm z) := rfl

lemma lie_WEquiv (v : Idx g → ℝ) :
    m.lie h hJ (h.WEquiv v) = m.real v := by
  rw [lie_apply, h.WEquiv.symm_apply_apply]

lemma lie_W (v : Idx g → ℂ) :
    m.lie h hJ (W τ *ᵥ v) = m.period v := by
  induction v using reIm with
  | _ x y =>
    rw [mulVec_add, mulVec_smul, map_add, map_add, map_smul, map_smul,
      period_real, period_real, ← lie_WEquiv m h hJ x, ← lie_WEquiv m h hJ y]
    rfl

lemma lie_mem_latticeQ_iff (z) :
    m.lie h hJ z ∈ A.latticeQ s ↔
      ∃ v : Idx g → ℚ, W τ *ᵥ (fun i => (v i : ℂ)) = z := by
  rw [lie_apply, mem]
  refine exists_congr fun v => ?_
  rw [h.WEquiv.eq_symm_apply, h.WEquiv_apply]
  simp only [Function.comp_def, Complex.ofReal_ratCast]

lemma lie_mem_lattice_iff (hi : m.Integral) (z) :
    m.lie h hJ z ∈ A.lattice s ↔
      ∃ v : Idx g → ℤ, W τ *ᵥ (fun i => (v i : ℂ)) = z := by
  rw [lie_apply, hi]
  refine exists_congr fun v => ?_
  rw [h.WEquiv.eq_symm_apply, h.WEquiv_apply]
  simp only [Function.comp_def, Complex.ofReal_intCast]

section
variable (e : (Fin g → ℂ) ≃ₗ[ℂ] A.Lie s)
  (he : ∀ z, e z ∈ A.lattice s ↔ ∃ v : Idx g → ℤ, W τ *ᵥ (fun i => (v i : ℂ)) = z)

/-- Integral marking constructor from specified Lie coordinates. -/
def ofLie : A.Mark s (Idx g) :=
  .ofIntegral (h.WEquiv.toLinearEquiv.trans (e.restrictScalars ℝ)) (by
    intro x
    refine (he (h.WEquiv x)).trans (exists_congr fun v => ?_)
    rw [← h.WEquiv.injective.eq_iff]
    simp only [h.WEquiv_apply, Function.comp_def, Complex.ofReal_intCast])

lemma ofLie_integral : (ofLie h e he).Integral := ofIntegral_integral _ _

lemma ofLie_real (v) : (ofLie h e he).real v = e (h.WEquiv v) := rfl

lemma ofLie_J : (ofLie h e he).J = C τ := by
  rw [J_eq_iff]
  intro v
  rw [ofLie_real, ofLie_real, h.WEquiv_C, map_smul]

lemma ofLie_lie : (ofLie h e he).lie h (ofLie_J ..) = e :=
  LinearEquiv.ext fun z => by rw [lie_apply, ofLie_real, h.WEquiv.apply_symm_apply]

end

end AGp.Mark

namespace Theta

/-! ## One-point algebraization -/

/-- An explicit algebraic theta-model of a single Siegel point.

Includes a marking of the lattice matching the Siegel point and a
projective embedding. In the specified Lie coordinates, the exponential
has homogeneous coordinates the `d`-th powers of theta functions for
characteristics in `K`. -/
structure Model (τ : Mat g) {S : Scheme.{0}} (s : S.pt ℂ) where
  A : AGp S
  mark : A.Mark s (Idx g)
  siegel : IsSiegel τ
  av : A.AbVar
  integral : mark.Integral
  eq : mark.J = C τ
  K : Finset (TChar g)
  d : ℕ
  pos : 0 < d
  f : A.alg.X ⟶ PSpace K
  closed : IsClosedImmersion (Limits.prod.lift A.alg.π f)
  rep (z : Fin g → ℂ) :
    PSpace.Rep (f.pt (A.exp s (mark.lie siegel eq z)).val)
      (fun a => θχ a.val τ z ^ d)

/-- Algebraic model over ℂ; also over the algebraic numbers in the
arithmetic case. Any prescribed finite set `K` of characteristics can be
included. -/
class Algebraize : Prop where
  complex {g : ℕ} {τ : Mat g} (h : IsSiegel τ) (K : Finset (TChar g)) :
    ∃ X : Model τ (Sp.pt (.id ℂ)), K ⊆ X.K
  arithmetic {g : ℕ} {τ : Mat g} (h : IsSiegel τ) (ha : IsArithmetic τ) (K : Finset (TChar g)) :
    ∃ X : Model τ (Sp.pt (algebraMap qbar ℂ)), K ⊆ X.K

lemma Algebraize.exists_mark [Algebraize] {τ : Mat g} (h : IsSiegel τ) (ha : IsArithmetic τ) :
    ∃ (A : AGp (Sp qbar)) (m : A.Mark (Sp.pt (algebraMap qbar ℂ)) (Idx g)),
      A.AbVar ∧ m.Integral ∧ m.J = C τ :=
  let ⟨X, _⟩ := Algebraize.arithmetic h ha ∅
  ⟨X.A, X.mark, X.av, X.integral, X.eq⟩

/-- Realize a polarizable complex structure in rational homology. -/
class Polarized : Prop where
  realize {n : Type} [Fintype n] [DecidableEq n]
      (J : Matrix n n ℝ) (F : Matrix n n ℚ)
      (hsq : J * J = -1) (halt : Fᵀ = -F) (hpos : (F.map Rat.cast * J).PosDef) :
    ∃ (A : AGp (Sp ℂ)) (m : A.Mark (Sp.pt (.id ℂ)) n), A.AbVar ∧ m.J = J

/-- Every abelian variety over qbar has a marking described up to isogeny
by an arithmetic Siegel point. -/
class Descends : Prop where
  exists_mark (A : AGp (Sp qbar)) (h : A.AbVar) :
    ∃ (g : ℕ) (τ : Mat g) (m : A.Mark (Sp.pt (algebraMap qbar ℂ)) (Idx g)),
      IsSiegel τ ∧ IsArithmetic τ ∧ m.J = C τ

/-! ## Local theta family -/

abbrev qc : (Sp qbar).pt ℂ := Sp.pt (algebraMap qbar ℂ)

abbrev qq : (Sp qbar).pt qbar := Sp.pt (.id qbar)

def qlift {S : SchFT qbar} (s : S.pt qq) : S.pt qc :=
  (s.map (algebraMap qbar ℂ)).cast (by simp [qc, qq])

lemma qlift_val {S : SchFT qbar} (s : S.pt qq) :
    (qlift s).val = s.val.map (algebraMap qbar ℂ) := rfl

open Filter Topology

/-- A local theta family through a chosen arithmetic point. Over an open
neighborhood `U` we have a marking, with periods in the prescribed slice.
The marking is continuous in the sense of its uniformizing map. There is
also a level structure extending mod-3 data of the marking globally.

The period map has a weak openness property on arithmetic points: any
smaller neighborhood sees, on qbar points of the base, at least the
arithmetic part of some nonempty open of the slice. -/
structure FamilyData (D : Loc g) (τ₀ : Mat g) where
  S : SchFT qbar
  affine : IsAffine S.X
  smooth : Smooth S.π
  connected : ConnectedSpace (S.pt qc)
  o : S.pt qq
  A : AGp S.X
  av : A.AbVar
  U : Set (S.pt qc)
  isOpen : IsOpen U
  mem : qlift o ∈ U
  τ : S.pt qc → Mat g
  cont : ContinuousOn τ U
  center : τ (qlift o) = τ₀
  mem_loc (s : S.pt qc) : s ∈ U → τ s ∈ loc D
  mark (s : U) : A.Mark s.val.val (Idx g)
  integral (s : U) : (mark s).Integral
  eq (s : U) : (mark s).J = C (τ s.val)
  continuous : Continuous (fun (p : U × (Idx g → ℝ)) =>
    (A.exp _ ((mark p.1).real p.2)).val)
  level (i : Idx g) (s : S.pt qc) : A.pt s.val
  level_continuous (i) : Continuous (fun s => (level i s).val)
  level_three (i : Idx g) (s : S.pt qc) : (3 : ℕ) • level i s = 0
  level_eq (i) (s : U) :
    level i s.val = A.exp _ ((3 : ℝ)⁻¹ • (mark s).basisReal i)
  sweep (V : Set (S.pt qc)) (h : V ∈ 𝓝 (qlift o)) :
    ∃ W, IsOpen W ∧ (loc D ∩ W).Nonempty ∧
      ∀ z ∈ loc D ∩ W, IsArithmetic z →
        ∃ s : S.pt qq, qlift s ∈ U ∩ V ∧ τ (qlift s) = z

class Family : Prop where
  exists_family {g : ℕ} (D : Loc g) (τ₀ : Mat g) (h : τ₀ ∈ loc D) (ha : IsArithmetic τ₀) :
    Nonempty (FamilyData D τ₀)

/-- Theta ratio derivatives in algebraic directions.

For any rational marking with `J = C τ` at an arithmetic point, the
derivative at the origin of a theta ratio (where both values are nonzero)
is algebraic on directions from the rational Lie algebra (over qbar). -/
class Derivative : Prop where
  arithmetic {g : ℕ} {τ : Mat g} (h : IsSiegel τ) (ha : IsArithmetic τ)
      {A : AGp (Sp qbar)} (hav : A.AbVar)
      (m : A.Mark qc (Idx g)) (he : m.J = C τ)
      {a b : TChar g} (hne₁ : θ₀ a τ ≠ 0) (hne₂ : θ₀ b τ ≠ 0)
      (v : A.ratLie) :
    fderiv ℂ (fun z => θχ a τ z / θχ b τ z) 0
      ((m.lie h he).symm (A.extend qc v)) ∈ qbar

/-- Polarized case via rational symplectic normalization. -/
theorem Polarized.assemblyStep [Algebraize] : Polarized where
  realize J F hs ha hpos := by
    obtain ⟨g, P, Q, τ, hp, hq, _, h, he⟩ := siegel_normalize J F hs ha hpos
    obtain ⟨X, _⟩ := Algebraize.complex h ∅
    refine ⟨X.A, X.mark.change Q P hq hp, X.av, AGp.Mark.change_J_eq _ _ _ _ _ _ ?_⟩
    rw [X.eq]
    change rx Q * J = C τ * rx Q
    calc
      _ = rx Q * J * (rx P * rx Q) := by rw [← rx_mul, hp, rx_one, Matrix.mul_one]
      _ = _ := by
        rw [← Matrix.mul_assoc, Matrix.mul_assoc _ J, ← he, ← Matrix.mul_assoc _ _ (C τ),
          ← rx_mul, hq, rx_one, Matrix.one_mul]

/-- Over qbar, up to isogeny there is a projective embedding realizing large
multiplications by homogeneous polynomial systems, in exactly the square
degree. -/
class SquareDegree : Prop where
  realize (A : AGp (Sp qbar)) (h : A.AbVar) :
    ∃ (B : AGp (Sp qbar)) (f : A ⟶ B) (g : B ⟶ A) (n : ℕ)
      (ι : Type) (_ : Finite ι) (i : B.alg.X ⟶ PSpace ι),
      B.AbVar ∧ 0 < n ∧ f ≫ g = n • 𝟙 A ∧ g ≫ f = n • 𝟙 B ∧
      IsClosedImmersion (Limits.prod.lift B.alg.π i) ∧
      ∀ᶠ m : ℕ in atTop, ∃ P : ι → MvPolynomial ι qbar,
        (∀ j, (P j).IsHomogeneous (m ^ 2)) ∧
        ∀ (x : B.ratPt) (v : ι → qbar), PSpace.Rep (i.pt x.val) v →
          PSpace.Rep (i.pt (m • x).val) (fun j => (P j).eval v)

end Theta
end OAI.NumberTheory.Transcendence
