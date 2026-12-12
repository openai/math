module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Walk
public import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
public import OAI.NumberTheory.Transcendence.Geo.Betti.IntegralGL

/-!
# Bases and walks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open AlgebraicGeometry Module Matrix Betti Curves

variable {k l : Type} [CommRing k] [CommRing l] [Algebra ℚ k] [Algebra ℚ l]
  {s : k →+* ℂ} {x : k} {t : l →+* ℂ} {y : l}

namespace Stage

variable (S : Stage)
variable {I : Type*} {z : S.base.plane}

abbrev coeff (s : k →+* ℂ) (x : k) (A D : Type) [CommRing A] [CommRing D] [Algebra A D] :
    S.B s x A →ₗ[A] S.B s x D :=
  (S.atPt x).castB (Sp.pt s) S.r A D

abbrev hereCoeff (A D : Type) [CommRing A] [CommRing D] [Algebra A D] :
    S.hereB A →ₗ[A] S.hereB D := S.coeff _ _ A D

abbrev LatticeBasis (s : k →+* ℂ) (x : k) (b : Basis I ℚ (S.B s x ℚ)) :=
  IntegralBasis (S.coeff s x ℤ ℚ) b

abbrev Based (b : Basis I ℚ (S.hereB ℚ)) :=
  IntegralBasis (S.hereCoeff ℤ ℚ) b

variable [StiffGeometry]

lemma coeff_walk (A D : Type) [CommRing A] [CommRing D] [Algebra A D]
    (hx : s x = (z : ℂ)) (γ : πpath S.base.anchor z) (v) :
    S.coeff s x A D (S.walk A s x hx γ v) = S.walk D s x hx γ (S.hereCoeff A D v) :=
  S.postS_walk ..

lemma walk_basis {b : Basis I ℚ (S.hereB ℚ)} (hb : S.Based b)
    (hx : s x = (z : ℂ)) (γ : πpath S.base.anchor z) :
    S.LatticeBasis s x (b.map (S.walk ℚ s x hx γ)) := by
  let walk := (S.walk ℚ s x hx γ).toLinearMap.toAddMonoidHom.toIntLinearMap
  change Submodule.span ℤ (Set.range (b.map (S.walk ℚ s x hx γ))) =
    LinearMap.range (S.coeff s x ℤ ℚ)
  have hspan : Submodule.span ℤ (Set.range b) = LinearMap.range (S.hereCoeff ℤ ℚ) := hb
  rw [show ⇑(b.map (S.walk ℚ s x hx γ)) = walk ∘ b from funext (b.map_apply _),
    Set.range_comp, ← Submodule.map_span, hspan]
  apply SetLike.ext
  intro y
  constructor
  · intro hy
    obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨_, S.coeff_walk ℤ ℚ hx γ v⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨u, rfl⟩ := (S.walk ℤ s x hx γ).surjective v
    exact Submodule.mem_map.mpr ⟨_, ⟨u, rfl⟩, (S.coeff_walk ℤ ℚ hx γ u).symm⟩

lemma coords_walk [Finite I] {b : Basis I ℚ (S.hereB ℚ)} (hb : S.Based b)
    (hx : s x = (z : ℂ)) (γ : πpath S.base.anchor z) (v) :
    (S.walk_basis hb hx γ).coords (S.walk ℤ s x hx γ v) = hb.coords v := by
  funext j
  apply IsFractionRing.injective ℤ ℚ
  rw [IntegralBasis.coords_apply, IntegralBasis.coords_apply, S.coeff_walk,
    Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

variable [Fintype I] [DecidableEq I] (b : Basis I ℚ (S.hereB ℚ)) (hb : S.Based b)

include hb in
lemma exists_monodromy (p : S.base.Loop) :
    ∃ M : GL I ℤ, GeneralLinearGroup.map (algebraMap ℤ ℚ) M =
      LinearEquiv.toGL b b (S.walk ℚ _ _ S.based p) :=
  hb.exists_GL hb _ (S.walk ℤ _ _ S.based p).surjective _ (S.coeff_walk _ _ S.based p)

/-- Integral monodromy in lattice basis. -/
def monodromy (p : S.base.Loop) : GL I ℤ :=
  (S.exists_monodromy b hb p).choose

lemma map_monodromy (p : S.base.Loop) :
    GeneralLinearGroup.map (algebraMap ℤ ℚ) (S.monodromy b hb p) =
      LinearEquiv.toGL b b (S.walk ℚ _ _ S.based p) :=
  (S.exists_monodromy b hb p).choose_spec

lemma monodromy_matrix (p : S.base.Loop) :
    (S.monodromy b hb p).val.map (algebraMap ℤ ℚ) =
      LinearMap.toMatrix b b (S.walk ℚ _ _ S.based p).toLinearMap :=
  congrArg Units.val (S.map_monodromy b hb p)

lemma coords_monodromy (p : S.base.Loop) (v) :
    hb.coords (S.walk ℤ _ _ S.based p v) = (S.monodromy b hb p).val *ᵥ hb.coords v :=
  (hb.mulVec_coords hb _ (S.monodromy_matrix b hb p) (S.coeff_walk ℤ ℚ S.based p v)).symm

lemma eq_monodromy_iff (p : S.base.Loop) (M : GL I ℤ) :
    M = S.monodromy b hb p ↔
      GeneralLinearGroup.map (algebraMap ℤ ℚ) M =
        LinearEquiv.toGL b b (S.walk ℚ _ _ S.based p) := by
  rw [← S.map_monodromy b hb]
  exact ⟨congrArg _, fun h => Units.ext (Matrix.ext fun i j =>
    IsFractionRing.injective ℤ ℚ (congrArg (fun m : GL I ℚ => m.val i j) h))⟩

@[simp] lemma monodromy_refl : S.monodromy b hb (.refl _) = 1 := by
  rw [eq_comm, eq_monodromy_iff, walk_refl, map_one, LinearEquiv.toGL_refl]

lemma monodromy_trans (p q : S.base.Loop) :
    S.monodromy b hb (p.trans q) = S.monodromy b hb q * S.monodromy b hb p := by
  rw [eq_comm, eq_monodromy_iff, map_mul, map_monodromy, map_monodromy,
    S.walk_trans _ S.based, LinearEquiv.toGL_trans b b]; rfl

lemma monodromy_symm (p : S.base.Loop) :
    S.monodromy b hb p.symm = (S.monodromy b hb p)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← monodromy_trans, Path.Homotopic.Quotient.trans_symm,
    monodromy_refl]

end Stage

namespace Setup

variable (S : Setup) [StiffGeometry] {z : S.base.plane}

def atBasis (s : k →+* ℂ) (x : k) (hx : s x = (z : ℂ)) (γ : πpath S.base.anchor z) :
    Basis S.indices ℚ (S.B s x ℚ) :=
  S.b.map (S.walk ℚ s x hx γ)

lemma atBasis_apply (hx : s x = (z : ℂ)) (γ : πpath S.base.anchor z) (i) :
    S.atBasis s x hx γ i = S.walk ℚ s x hx γ (S.b i) :=
  S.b.map_apply ..

lemma atBasis_refl :
    S.atBasis _ _ S.based (.refl _) = S.b := by
  ext i
  rw [atBasis_apply, Stage.walk_refl]
  rfl

lemma change_atBasis (hx : s x = (z : ℂ)) (hy : t y = (z : ℂ))
    (f : k →+* l) (h : f x = y) (ht : (Sp.map f).pt (Sp.pt t) = Sp.pt s)
    (γ : πpath S.base.anchor z) (i) :
    (S.change f h).pullB ℚ S.r ht (S.atBasis s x hx γ i) =
      S.atBasis t y hy γ i := by
  rw [atBasis_apply, atBasis_apply, S.change_walk ℚ hx hy f h ht]

lemma repr_walk (hx : s x = (z : ℂ)) (γ : πpath S.base.anchor z) (v) :
    (S.atBasis s x hx γ).repr (S.walk ℚ s x hx γ v) = S.b.repr v := by
  rw [atBasis, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

end Setup

end OAI.NumberTheory.Transcendence.MumfordTate.M
