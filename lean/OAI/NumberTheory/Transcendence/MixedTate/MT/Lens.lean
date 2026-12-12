module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Arch
public import OAI.NumberTheory.Transcendence.MixedTate.MT.Stage
public import OAI.NumberTheory.Transcendence.MixedTate.MT.IsMixedTate
public import OAI.NumberTheory.Transcendence.Groups.RSys.Monoidal

/-!
# Realization lens

From effective mixed Tate motives to systems as a symmetric monoidal
functor. Shared construction for Hodge and Nori realizations.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory Module Matrix
open scoped Kronecker

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open Groups MatrixApprox RSys Pred DAgm

section

variable {a b c d M N P Q : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  [AddCommGroup P] [Module ℚ P] [AddCommGroup Q] [Module ℚ Q]
  [Fintype a] [Fintype b] [DecidableEq b] [Fintype c] [Fintype d] [DecidableEq d]
  (x : Basis a ℚ M) (y : Basis b ℚ N) (z : Basis c ℚ P) (w : Basis d ℚ Q)
  (f : N →ₗ[ℚ] M) (g : Q →ₗ[ℚ] P)

lemma bm_apply (j i) : bm x y f j i = algebraMap ℚ ℂ (x.repr (f (y j)) i) :=
  LinearMap.toMatrixOver_apply (algebraMap ℚ ℂ) y x f i j

lemma bm_equiv (e : b ≃ d) (h : Q →ₗ[ℚ] M) (p : ∀i, f (y i) = h (w (e i))) :
    basisMap ℂ e * bm x y f = bm x w h := by
  rw [basisMap_mul]
  ext j i
  obtain ⟨j, rfl⟩ := e.surjective j
  rw [submatrix_apply, e.symm_apply_apply, bm_apply, bm_apply, p]; rfl

lemma bm_tensor :
    bm x y f ⊗ₖ bm z w g =
      bm (x.tensorProduct z) (y.tensorProduct w) (TensorProduct.map f g) := by
  unfold bm LinearMap.toMatrixOver
  rw [TensorProduct.toMatrix_map]
  ext
  simp only [kroneckerMap_apply, transpose_apply, map_apply, _root_.map_mul]

end

variable {k : Type} [Field k]
variable [MumfordTate.ArchTheory] (s : k →+* ℂ)

namespace Arch

abbrev un := bm (b _ _ s) (.singleton Unit ℚ) (unitB s ℚ).toLinearMap

abbrev cr (M N : DAgm k) :=
  bm (b 0 (M ⊗ N) s) ((b 0 M s).tensorProduct (b 0 N s))
    (TensorProduct.lift (crossB s ℚ (zero_add 0)))

variable [BettiDescent]
variable (X Y Z : DAgm k)

lemma assoc :
    basisMap ℂ (Equiv.prodAssoc ..) *
      ((cr s X Y ⊗ₖ mat 0 (𝟙 Z) s) * cr s (X ⊗ Y) Z) =
    ((mat 0 (𝟙 X) s ⊗ₖ cr s Y Z) * cr s X (Y ⊗ Z)) * mat 0 (α_ X Y Z).hom s := by
  unfold cr mat
  simp only [bm_tensor, ← bm_comp]
  apply bm_equiv
  rintro ⟨⟨i, j⟩, l⟩
  simp only [Equiv.prodAssoc_apply, Basis.tensorProduct_apply, LinearMap.comp_apply,
    TensorProduct.map_tmul, TensorProduct.lift.tmul, pullB_id, LinearMap.id_coe, id_eq]
  exact crossB_assoc s ℚ (zero_add 0) (zero_add 0) (zero_add 0) ..

lemma swap :
    basisMap ℂ (Equiv.prodComm ..) * cr s X Y =
      cr s Y X * mat 0 (β_ X Y).hom s := by
  unfold cr mat
  rw [← bm_comp]
  apply bm_equiv
  rintro ⟨i, j⟩
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, Basis.tensorProduct_apply,
    LinearMap.comp_apply, TensorProduct.lift.tmul]
  rw [crossB_comm]; simp

lemma left :
    basisMap ℂ (Equiv.punitProd _).symm =
    ((un s ⊗ₖ mat 0 (𝟙 X) s) * cr s (𝟙_ _) X) * mat 0 (λ_ X).inv s := by
  rw [← Matrix.mul_one (basisMap ℂ _), ← bm_id (b 0 X s)]
  unfold un cr mat
  rw [bm_tensor, ← bm_comp, ← bm_comp]
  apply bm_equiv
  intro
  simp [crossB_unit_left]

lemma right :
    basisMap ℂ (Equiv.prodPUnit _).symm =
    ((mat 0 (𝟙 X) s ⊗ₖ un s) * cr s X (𝟙_ _)) * mat 0 (ρ_ X).inv s := by
  rw [← Matrix.mul_one (basisMap ℂ _), ← bm_id (b 0 X s)]
  unfold un cr mat
  rw [bm_tensor, ← bm_comp, ← bm_comp]
  apply bm_equiv
  intro
  simp [crossB_unit_right]

variable {X Y Z}

lemma nat {W : DAgm k} (f : X ⟶ Y) (g : Z ⟶ W) :
    (mat 0 f s ⊗ₖ mat 0 g s) * cr s X Z =
      cr s Y W * mat 0 (f ⊗ₘ g) s := by
  unfold mat cr
  rw [bm_tensor, ← bm_comp, ← bm_comp]
  congr 1
  ext
  simp [pullB_crossB]

end Arch

omit [MumfordTate.ArchTheory] in
theorem pure_eff [Cell.KunB] [BettiDescent] {M : DAgm k} (x : Heart (Qpos k) M) :
    M.PureB s ℚ 0 := by
  induction x with
  | zero h => exact pureB_of_isZero s ℚ 0 h
  | line a _ => exact (basedBTate s a).pure ℚ
  | ext t _ _ i j =>
    obtain ⟨_, _, _, h⟩ := t
    exact pureB_extension s ℚ h i j

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

variable {I : Type*}

/-- Realization to systems satisfying p and sharing Betti matrices with Arch. -/
structure Lens (p : Pred qbar I) where
  sys (M : DAgm k) : RSys qbar I (Arch.H 0 M).n
  hom {M N} (f : M ⟶ N) : (sys M).IsHom (sys N) (Arch.mat 0 f s)
  unit : (sys (𝟙_ _)).IsHom (.unit ..) (Arch.un s)
  cross M N : (sys (M ⊗ N)).IsHom ((sys M).tens (sys N)) (Arch.cr s M N)
  mem {M} : Heart (Qpos k) M → p (sys M)

variable [BettiDescent]

namespace Lens

variable {s} {p : Pred qbar I} (L : Lens s p)

@[implicit_reducible] def view : EffMixed k ⥤ p.Obj where
  obj X := ⟨_, L.mem X.property⟩
  map f := ⟨_, L.hom f.hom⟩
  map_id _ := Pred.Hom.ext (Arch.mat_id ..)
  map_comp _ _ := Pred.Hom.ext (Arch.mat_comp ..)

variable (X Y : EffMixed k)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
lemma map_val {X Y : EffMixed k} (f : X ⟶ Y) :
    (L.view.map f).val = Arch.mat 0 f.hom s := rfl

instance : L.view.Additive where
  map_add := by
    intros
    apply Pred.Hom.ext
    rw [add_val, map_val, map_val, map_val]
    exact congrArg (fun u => u.b s) ((Arch.realize k 0).map_add)

variable [Fact p.TensorClosed]

def η : L.view.obj (𝟙_ _) ⟶ 𝟙_ _ := ⟨_, L.unit⟩

def δ : L.view.obj (X ⊗ Y) ⟶ L.view.obj X ⊗ L.view.obj Y := ⟨_, L.cross X.obj Y.obj⟩

instance : IsIso L.η := (Pred.isIso_iff _).mpr (bij_bm _ _ (unitB s ℚ).bijective)

instance [Cell.KunB] : IsIso (L.δ X Y) := (Pred.isIso_iff _).mpr (by
  have := Arch.cross_isIso (M:=X.obj) (N:=Y.obj) (zero_add 0)
    fun t => Or.inl (pure_eff t X.property)
  have h := Folio.bij (Arch.cross X.obj Y.obj (zero_add 0)) s
  rw [Arch.cross_b] at h
  exact h)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
lemma natural {X Y Z W} (f : X ⟶ Y) (g : Z ⟶ W) :
    L.δ X Z ≫ (L.view.map f ⊗ₘ L.view.map g) =
    L.view.map (f ⊗ₘ g) ≫ L.δ Y W :=
  Pred.Hom.ext (Arch.nat s f.hom g.hom)

@[implicit_reducible] def oplax : L.view.OplaxMonoidal where
  η := L.η
  δ X Y := L.δ X Y
  δ_natural_left f Z := by simpa using L.natural f (𝟙 Z)
  δ_natural_right Z f := by simpa using L.natural (𝟙 Z) f
  oplax_associativity X Y Z := by
    rw [← Category.assoc]
    have e := Arch.assoc s X.obj Y.obj Z.obj
    rw [Arch.mat_id, Arch.mat_id] at e
    exact Pred.Hom.ext e
  oplax_left_unitality X := by
    have e := Arch.left s X.obj
    rw [Arch.mat_id] at e
    exact Pred.Hom.ext e
  oplax_right_unitality X := by
    have e := Arch.right s X.obj
    rw [Arch.mat_id] at e
    exact Pred.Hom.ext e

open Category

variable [Cell.KunB]

instance : L.view.Monoidal := by
  letI := L.oplax
  have : IsIso (Functor.OplaxMonoidal.η L.view) := inferInstanceAs (IsIso L.η)
  have h (X Y) : IsIso (Functor.OplaxMonoidal.δ L.view X Y) := inferInstanceAs (IsIso (L.δ X Y))
  exact Functor.Monoidal.ofOplaxMonoidal L.view

lemma η_eq : Functor.OplaxMonoidal.η L.view = L.η := rfl
lemma δ_eq : Functor.OplaxMonoidal.δ L.view X Y = L.δ X Y := rfl

instance : L.view.Braided where
  braided X Y := by
    rw [← cancel_epi (Functor.OplaxMonoidal.δ L.view X Y), Functor.Monoidal.δ_μ_assoc,
      ← cancel_mono (Functor.OplaxMonoidal.δ L.view Y X), assoc, assoc, Functor.Monoidal.μ_δ, comp_id,
      L.δ_eq X Y, L.δ_eq Y X]
    exact Pred.Hom.ext (Arch.swap s X.obj Y.obj).symm

end Lens

def SystemsGen : Pred qbar HT :=
  fun {n} _ _ X => ∃ M : DAgm k, M.IsMT ∧
    ∃ r : M.stripped.Frames s 0 n, X = r.hsys.dual

/-- The mixed Tate system model, at a specified embedding.
Always de Rham coefficients in qbar, even for fields smaller than qbar. -/
abbrev Systems : Pred qbar HT := (SystemsGen s).Generate

omit [MumfordTate.ArchTheory] [BettiDescent] in
lemma systems_qbar : Systems (algebraMap qbar ℂ) = IsMixedTate := rfl

omit [MumfordTate.ArchTheory] [BettiDescent] in
instance {l : Type} [Field l] (t : l →+* ℂ) : Fact (Systems t).TensorClosed :=
  ⟨(SystemsGen t).tensorClosed_generate⟩

abbrev lens : Lens s (Systems s) where
  sys M := (Arch.H 0 M).sys s
  hom f := ((Arch.realize k 0).map f).ok.mor s
  unit := by rw [Arch.un, ← Arch.unit_b]; exact Arch.unit.hom.ok.mor s
  cross M N := by rw [Arch.cr, ← Arch.cross_b]; exact (Arch.cross M N (zero_add 0)).ok.mor s
  mem h := .of ⟨_, isMT_iff.mpr h, Arch.frames .., rfl⟩

/-- The effective realization at one embedding. -/
abbrev render : EffMixed k ⥤ (Systems s).Obj := (lens s).view

/-- Identifying a concrete system model of the mixed Tate category.
`R` should be the specified effective tensor realization.
`Range` supplies the t-structure result and idempotent completeness for the
triangulated hulls, `Model` the actual tensor model for the stable heart.
We also spell out the object-level prescription as `systems`. -/
structure Identification {p : Pred qbar I} [Fact p.TensorClosed] (t : RSys qbar I Unit)
    (R : EffMixed k ⥤ p.Obj) [R.Braided] : Prop where
  range : Range k
  faithful : R.Faithful
  full : R.Full
  tate : (R.obj (pureObj (Qpos k) 1)).sys.Isomorphic t
  stable : Model k R
  systems {a : Type} [DecidableEq a] [Fintype a] (X : RSys qbar I a) :
    p X ↔ ∃ (n : ℕ) (M : EffMixed k), (X.tateTwist t n).Isomorphic (R.obj M).sys
  effective_subquotient {a : Type} [DecidableEq a] [Fintype a] (X : RSys qbar I a) (M : EffMixed k) :
    X.Subquotient (R.obj M).sys → ∃ N : EffMixed k, X.Isomorphic (R.obj N).sys

end OAI.NumberTheory.Transcendence.MixedTate.MT

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open Groups DAgm

/-- Identification result over `qbar`: the model is `IsMixedTate`.
(`systems_qbar` is definitional.) -/
def IdentificationTheorem : Prop :=
  ∃ (_ : BettiDescent) (_ : MumfordTate.ArchTheory) (_ : Cell.KunB),
    Identification hTate (render (algebraMap qbar ℂ))

end OAI.NumberTheory.Transcendence.MixedTate.MT
