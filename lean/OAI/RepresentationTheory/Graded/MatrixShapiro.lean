import OAI.RepresentationTheory.EquivariantMatrices
import OAI.RepresentationTheory.Graded.Products
import OAI.RepresentationTheory.Graded.Shapiro

/-!
Shapiro comparison with matrix coefficients and restriction to the diagonal subgroup.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable
    {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]
    {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}

variable
    {U' V' W' : Type}
    [AddCommGroup U'] [AddCommGroup V'] [AddCommGroup W']
    [Module ℂ U'] [Module ℂ V'] [Module ℂ W']
    {C' : Complex ℂ U'} {D' : Complex ℂ V'} {E' : Complex ℂ W'}

variable {N N' G G' P P' : Type} [Group N] [Group N'] [Group G] [Group G']
    [Group P] [Group P'] {R : DilationGroup N} {R' : DilationGroup N'} {O : CoordinateRing G}
      {O' : CoordinateRing G'}
    {S : DilationGroup P} {S' : DilationGroup P'}

variable {f : U →ₗ[ℂ] V} {g : V →ₗ[ℂ] W}
    {α : RationalRep S.O U} {ρ : RationalRep S.O V} {σ : RationalRep S.O W}
variable {f' : U' →ₗ[ℂ] V'} {g' : V' →ₗ[ℂ] W'}
    {α' : RationalRep S'.O U'} {ρ' : RationalRep S'.O V'} {σ' : RationalRep S'.O W'}
    {a : U' →ₗ[ℂ] U} {b : V' →ₗ[ℂ] V} {c : W' →ₗ[ℂ] W}
    {B : SemidirectProduct S R O} {B' : SemidirectProduct S' R' O'} {m : B.Map B'}

namespace MatrixModule
variable (X Y : MatrixModule O)

def matrixAction (g : G) : X.mats Y V →ₗ[ℂ] X.mats Y V :=
  X.conjugateAction Y (RationalRep.trivial O V) g

theorem matrixAction_mul (g h : G) (M : X.mats Y V) :
    X.matrixAction Y (g*h) M = X.matrixAction Y g (X.matrixAction Y h M) :=
  X.conjugateAction_mul Y (RationalRep.trivial _ _) g h M

@[simp] theorem matrixAction_one (M : X.mats Y V) :
    X.matrixAction Y 1 M = M := X.conjugateAction_one Y (RationalRep.trivial _ _) M

theorem matrixAction_map (f : V →ₗ[ℂ] W) (g : G) (M : X.mats Y V) :
    X.matrixAction Y g (Entry.map f M) = Entry.map f (X.matrixAction Y g M) :=
  X.conjugateAction_map Y (ρ := RationalRep.trivial O V) (σ := RationalRep.trivial O W)
    (fun _ _ => rfl) g M

theorem conjugateAction_matrixAction (η : RationalRep O V) (g : G) (M : X.mats Y V) :
    X.conjugateAction Y η g M = X.matrixAction Y g (Entry.map (η g) M) := rfl

theorem matrixAction_poly (r : RegularGroup O) (M : X.mats Y V) :
    IsPolynomial O (fun g => X.matrixAction Y g M) :=
  (X.act Y r (RationalRep.trivial _ _)).poly M

end MatrixModule

namespace IdentifiesRep
variable {k : G →* G'} {X Y : MatrixModule O} {X' Y' : MatrixModule O'}
    (x : IdentifiesRep k X' X) (y : IdentifiesRep k Y' Y)

def rewind : X.mats Y V →ₗ[ℂ] X'.mats Y' V where
  toFun M := Matrix.of fun i j => M (y.idx i) (x.idx j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rewind_apply (M : X.mats Y V) (i j) :
    x.rewind y M i j = M (y.idx i) (x.idx j) := rfl

theorem rewind_injective :
    Function.Injective (x.rewind (V := V) y) := by
  intro M N e
  ext i j
  obtain ⟨i, rfl⟩ := y.idx.surjective i
  obtain ⟨j, rfl⟩ := x.idx.surjective j
  exact congrArg (fun m => m i j) e

theorem rewind_map (f : V →ₗ[ℂ] W) (M : X.mats Y V) :
    x.rewind y (Entry.map f M) = Entry.map f (x.rewind y M) := rfl

theorem rewind_move (f : V →ₗ[ℂ] W) (M : X'.mats Y' V) :
    x.rewind y (x.move y f M) = Entry.map f M := by
  ext; simp [rewind_apply]

theorem rewind_matrixAction (g : G) (M : X.mats Y V) :
    x.rewind y (X.matrixAction Y g M) = X'.matrixAction Y' (k g) (x.rewind y M) := by
  ext i j
  rw [rewind_apply, MatrixModule.matrixAction, MatrixModule.conjugateAction_apply, ← x.idx.sum_comp]
  simp [← y.idx.sum_comp, x.m, y.m, MatrixModule.matrixAction, MatrixModule.conjugateAction_apply,
      rewind_apply]
  rfl

end IdentifiesRep

namespace SemidirectProduct.Map
variable {X Y : MatrixModule S.O} {X' Y' : MatrixModule S'.O}
    (x : IdentifiesRep m.p X' X) (y : IdentifiesRep m.p Y' Y)

theorem Induced.move (ind : m.Induced α' α a) :
    m.Induced (X'.act Y' S'.regular α') (X.act Y S.regular α) (x.move y a) := by
  intro θ p e
  let φ (z : P') := X'.matrixAction Y' z⁻¹ (x.rewind y (θ z))
  have pp : IsPolynomial S'.O φ :=
    (p.map (x.rewind y)).app (l := fun z => X'.matrixAction Y' z⁻¹)
      (fun M => (X'.matrixAction_poly Y' S'.regular M).comp S'.regular.reg_inv)
  have pe (t : P) (z : P') :
      φ (m.p t * z) = Entry.map (α t) (φ z) := by
    unfold φ
    rw [e, MatrixModule.act_def, MatrixModule.conjugateAction_matrixAction, x.rewind_matrixAction,
      ← MatrixModule.matrixAction_mul, mul_inv_rev, inv_mul_cancel_right,
      x.rewind_map, MatrixModule.matrixAction_map]
  choose v hv uv using fun i j => ind (fun z => φ z i j)
    (pp.map (Matrix.entryLinearMap ℂ _ i j))
    (fun t z => by rw [pe, Entry.map_apply])
  refine ⟨Matrix.of v, fun z => x.rewind_injective y ?_, fun M hm => ?_⟩
  · rw [x.rewind_move, MatrixModule.act_def, MatrixModule.conjugateAction_matrixAction,
        ← MatrixModule.matrixAction_map,
      show Entry.map a (Entry.map (α' z) (Matrix.of v)) = φ z from
        Matrix.ext fun i j => hv i j z]
    simp [φ, ← MatrixModule.matrixAction_mul]
  · ext i j
    exact uv i j _ fun z => by
      unfold φ
      rw [← hm z, x.rewind_move, MatrixModule.act_def, MatrixModule.conjugateAction_matrixAction,
        ← MatrixModule.matrixAction_map, ← MatrixModule.matrixAction_mul, inv_mul_cancel, MatrixModule.matrixAction_one]
      rfl

end SemidirectProduct.Map

namespace SemidirectProduct
variable (B : SemidirectProduct S R O) (X Y : MatrixModule O)

abbrev inflateRep : MatrixModule S.O where
  indices := X.indices
  matrixRep := {
    m := fun t => X.m (B.base t)
    one' := by rw [map_one]; exact X.matrixRep.one'
    mul := fun _ _ => by rw [map_mul,X.mul]
    regular := fun i j => B.reg_base (X.matrixRep.regular i j)
  }

theorem inflateRep_matrixAction (t : P) (M : X.mats Y U) :
    (B.inflateRep X).matrixAction (B.inflateRep Y) t M = X.matrixAction Y (B.base t) M := by
  ext; simp [MatrixModule.matrixAction, MatrixModule.conjugateAction_apply, inflateRep, MatrixModule.m]
  rfl

def conjugateAction (α : RationalRep S.O U) : RationalRep S.O (X.mats Y U) :=
  (B.inflateRep X).act (B.inflateRep Y) S.regular α

theorem conjugateAction_act (t : P) (M : X.mats Y U) :
    B.conjugateAction X Y α t M = X.matrixAction Y (B.base t) (Entry.map (α t) M) := by
  rw [conjugateAction, MatrixModule.act_def, MatrixModule.conjugateAction_matrixAction]
  exact B.inflateRep_matrixAction X Y t _

theorem conjugateAction_compatibleAction (h : S.CompatibleAction C α) :
    S.CompatibleAction (Entry.cx _ _ C) (B.conjugateAction X Y α) where
  compat z t M := by
    rw [conjugateAction_act, conjugateAction_act]
    unfold DilationGroup.ν
    rw [B.base_dilate,
      show (Entry.cx Y.indices X.indices C).toGrading =
        Entry.levels _ _ C.toGrading from rfl,
      Entry.scale_levels, Entry.scale_levels, ← MatrixModule.matrixAction_map]
    congr 1
    ext
    exact h.compat _ _ _
  d t M := by
    change Entry.map C.d _ = B.conjugateAction X Y α t (Entry.map C.d M)
    rw [conjugateAction_act, conjugateAction_act, ← MatrixModule.matrixAction_map]
    congr 1
    ext
    exact h.d _ _

theorem conjugateAction_inc (n : N) (M : X.mats Y U) :
    B.conjugateAction X Y α (B.inc n) M = Entry.map (α (B.inc n)) M := by
  simp [conjugateAction_act]

theorem conjugateAction_con (g : G) (M : X.mats Y U) :
    B.conjugateAction X Y α (B.con g) M = X.conjugateAction Y (B.onG α) g M := by
  simp [conjugateAction_act, MatrixModule.conjugateAction_matrixAction]

end SemidirectProduct

namespace Entry
variable {I J : Type}

/-- Pull entries outside a tensor. -/
def distributeMatrix : V ⊗[ℂ] Matrix I J U →ₗ[ℂ] Matrix I J (V ⊗[ℂ] U) where
  toFun t := Matrix.of fun i j => (Matrix.entryLinearMap ℂ U i j).lTensor _ t
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
@[simp] private lemma distributeMatrix_tmul (v : V) (M : Matrix I J U) (i : I) (j : J) :
    distributeMatrix (v ⊗ₜ[ℂ] M) i j = v ⊗ₜ[ℂ] M i j := rfl

theorem distributeMatrix_single [DecidableEq I] [DecidableEq J]
    (i : I) (j : J) (t : V ⊗[ℂ] U) :
    distributeMatrix ((Matrix.singleLinearMap ℂ i j).lTensor _ t) = Matrix.single i j t := by
  induction t with
  | add => simp [Matrix.single_add, *]
  | tmul =>
    ext a b
    by_cases h : i = a ∧ j = b <;> simp [h]

variable [Fintype I] [Fintype J]

theorem distributeMatrix_inverse (t : V ⊗[ℂ] Matrix I J U) :
    ∑ i, ∑ j, (Matrix.singleLinearMap ℂ i j).lTensor _ (distributeMatrix t i j) = t := by
  induction t with
  | add => simp [Finset.sum_add_distrib, *]
  | tmul => simp [← TensorProduct.tmul_sum, ← Matrix.matrix_eq_sum_single]

theorem distributeMatrix_bij :
    Function.Bijective (distributeMatrix (I := I) (J := J) (V := V) (U := U)) := by
  constructor
  · intro s t h
    rw [← distributeMatrix_inverse s, h, distributeMatrix_inverse]
  · intro M
    exact ⟨∑ i, ∑ j, (Matrix.singleLinearMap ℂ i j).lTensor _ (M i j),
      by simp [distributeMatrix_single, ← Matrix.matrix_eq_sum_single]⟩

theorem boundedBelow {k : ℤ} (h : BoundedBelow C k) :
    BoundedBelow (cx I J C) k := by
  intro d M hm ne
  by_contra e
  apply ne
  ext i j
  exact not_not.mp (fun nz => e (h (mem.mp hm i j) nz))

end Entry

namespace SemidirectProduct
variable (B : SemidirectProduct S R O) (X Y : MatrixModule O)

theorem distributeMatrix_conjugateAction (g : G) (t : R.Form True ⊗[ℂ] X.mats Y U) :
    Entry.distributeMatrix (B.diagonalAction (B.conjugateAction X Y α) g t) =
      X.conjugateAction Y (B.diagonalAction α) g (Entry.distributeMatrix t) := by
  induction t with
  | add => simp only [map_add, *]
  | tmul =>
    ext i j
    simp [B.conjugateAction_con, MatrixModule.conjugateAction_apply, TensorProduct.tmul_sum]

theorem distributeMatrix_chainCompatible (h : S.CompatibleAction C α) :
    ChainCompatible (B.fullCE (B.conjugateAction_compatibleAction X Y h))
      (Entry.cx _ _ (B.fullCE h)) Entry.distributeMatrix := by
  rw [Entry.chainCompatible_iff]
  intro i j
  have := (R.twistingCochain_tau True).chainCompatible_coeff
    (B.compatibleAction (B.conjugateAction_compatibleAction X Y h)) (B.compatibleAction h) (Entry.entry C i j)
    (fun n M => by rw [onN_act, conjugateAction_inc]; rfl)
  exact this

def matrixSectionEquiv : B.sections (B.conjugateAction X Y α) →ₗ[ℂ] X.hom Y (B.diagonalAction α) :=
  Entry.distributeMatrix.restrict (fun t ht g => by rw [← B.distributeMatrix_conjugateAction, ht])

@[simp] theorem matrixSectionEquiv_val (t : B.sections (B.conjugateAction X Y α)) :
    (B.matrixSectionEquiv X Y t).val = Entry.distributeMatrix t.val := rfl

theorem matrixSectionEquiv_bij :
    Function.Bijective (B.matrixSectionEquiv X Y (α := α)) := by
  refine ⟨fun _ _ e => Subtype.ext (Entry.distributeMatrix_bij.1
    (show Entry.distributeMatrix _ = _ from congrArg Subtype.val e)), ?_⟩
  rintro ⟨M, hm⟩
  obtain ⟨t, rfl⟩ := Entry.distributeMatrix_bij.2 M
  exact ⟨⟨t, fun g => Entry.distributeMatrix_bij.1 (by rw [distributeMatrix_conjugateAction, hm])⟩,
      Subtype.ext rfl⟩

theorem matrixSectionEquiv_quasiIso (h : S.CompatibleAction C α) :
    QuasiIso (B.ce (B.conjugateAction_compatibleAction X Y h)) (X.cx Y (B.equivariantComplex h))
      (B.matrixSectionEquiv X Y) :=
  QuasiIso.bij
    ((X.into Y (B.equivariantComplex h)).cancel_left (Submodule.subtype_injective _)
      ((B.distributeMatrix_chainCompatible X Y h).comp (B.into _)))
    (B.matrixSectionEquiv_bij X Y)

end SemidirectProduct

namespace SemidirectProduct.Map
variable {X Y : MatrixModule O} {X' Y' : MatrixModule O'}
    (x : IdentifiesRep m.g X' X) (y : IdentifiesRep m.g Y' Y)

abbrev inflateRepIdentifiesRep (x : IdentifiesRep m.g X' X) :
    IdentifiesRep m.p (B'.inflateRep X') (B.inflateRep X) :=
  ⟨x.idx, fun t i j => by
    change X.m (B.base t) (x.idx i) (x.idx j) = X'.m (B'.base (m.p t)) i j
    rw [x.m, m.base]⟩

theorem Equivariant.move (h : m.Equivariant α' α a) :
    m.Equivariant (B'.conjugateAction X' Y' α') (B.conjugateAction X Y α) (x.move y a) :=
  fun t M => ((inflateRepIdentifiesRep x).conjugateAction (inflateRepIdentifiesRep y) h t M).symm

theorem Induced.conjugateAction (ind : m.Induced α' α a) :
    m.Induced (B'.conjugateAction X' Y' α') (B.conjugateAction X Y α) (x.move y a) :=
  ind.move (inflateRepIdentifiesRep x) (inflateRepIdentifiesRep y)

theorem Equivariant.intertwinesAlong_raw (h : m.Equivariant α' α a) :
    IntertwinesAlong m.g (B'.diagonalAction α') (B.diagonalAction α) (m.raw a) :=
  m.raw_diagonalAction h

theorem matrixSectionEquiv_invariantMap (h : m.Equivariant α' α a)
    (t : B'.sections (B'.conjugateAction X' Y' α')) :
    B.matrixSectionEquiv X Y (m.invariantMap (h.move x y) t) =
      x.map y h.intertwinesAlong_raw (B'.matrixSectionEquiv X' Y' t) := by
  apply Subtype.ext
  simp only [matrixSectionEquiv_val, invariantMap_val, IdentifiesRep.map_val]
  induction t.val with
  | add => simp only [map_add, *]
  | tmul => ext; simp [IdentifiesRep.move]

theorem matrix_shapiro {k : ℤ} (sh : m.HasEquivariantProjection)
    (h' : S'.CompatibleAction C' α') (h : S.CompatibleAction C α)
    (hk : BoundedBelow C k) (e : m.Equivariant α' α a) (l : ChainCompatible C' C a)
    (ind : m.Induced α' α a) :
    QuasiIso (X'.cx Y' (B'.equivariantComplex h')) (X.cx Y (B.equivariantComplex h))
      (x.map y e.intertwinesAlong_raw) := by
  have ce := shapiro sh
    (B'.conjugateAction_compatibleAction X' Y' h') (B.conjugateAction_compatibleAction X Y h) (Entry.boundedBelow hk)
    (e.move x y) (x.chainCompatible_move y l) (ind.conjugateAction x y)
  exact (B'.matrixSectionEquiv_quasiIso X' Y' h').pre
    (x.chainCompatible y _ _ e.intertwinesAlong_raw (m.raw_chainCompatible h' h e l))
    (((B.matrixSectionEquiv_quasiIso X Y h).comp ce).congr (matrixSectionEquiv_invariantMap x y e))

end SemidirectProduct.Map

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped Classical TensorProduct

open OAI.Algebra.BigradedComplex Algebraic

variable {P N G : Type} [Group P] [Group N] [Group G]
    {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}
    (B : SemidirectProduct S R O)
    {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module ℂ U] [Module ℂ V]
    {D : Complex ℂ U} {E : Complex ℂ V}
    {α : RationalRep (S.O.prod S.O) U} {ρ : RationalRep S.O V} {e : U →ₗ[ℂ] V}

theorem SemidirectProduct.diag_hasEquivariantProjection :
    (SemidirectProduct.Map.diag B).HasEquivariantProjection :=
  ⟨fun p => (B.tail (p.1⁻¹))⁻¹,
    R.regular.reg_inv.comp (B.reg_tail.comp (S.regular.reg_inv.comp IsRegular.fst)),
    fun n y => by
      change (B.tail ((B.inc n * y.1)⁻¹))⁻¹ = _
      rw [mul_inv_rev, ← map_inv, B.tail_mul_inc, mul_inv_rev, inv_inv]⟩

theorem InducedAction.induced (g : InducedAction α ρ e) :
    (SemidirectProduct.Map.diag B).Induced α ρ e := by
  rw [SemidirectProduct.Map.induced_iff]
  refine ⟨fun θ ht eq => ?_, fun k hk => g.detect k (fun _ => hk _)⟩
  have r : IsRegular S.O (S.O.prod S.O) (fun p : P => (1, p)) :=
    (IsRegular.const 1).pair IsRegular.id

  obtain ⟨k, hk⟩ := g.lift (fun p => θ (1, p)) (ht.comp r)
  refine ⟨k, ?_⟩
  rintro ⟨a, b⟩
  rw [show (a, b) = (a, a) * (1, a⁻¹ * b) by ext <;> simp]
  rw [α.mul, g.diag, hk]
  exact (eq a _).symm

theorem SemidirectProduct.intertwinesAlong_diag (h : IntertwinesAlong (groupDiagonal P) α ρ e) :
    IntertwinesAlong (groupDiagonal G) ((B.prod B).diagonalAction α) (B.diagonalAction ρ)
      ((SemidirectProduct.Map.diag B).raw e) :=
  (SemidirectProduct.Map.diag B).raw_diagonalAction h

theorem SemidirectProduct.diag_shapiro (X Y : MatrixModule O)
    (h : (S.prod S).CompatibleAction D α) (h' : S.CompatibleAction E ρ)
    (g : InducedAction α ρ e) {k : ℤ} (b : BoundedBelow E k) (l : ChainCompatible D E e) :
    QuasiIso (X.toCol.cx Y.toRow ((B.prod B).equivariantComplex h))
      (X.cx Y (B.equivariantComplex h'))
      (X.identifiesRepCol.map Y.identifiesRepRow (B.intertwinesAlong_diag g.intertwinesAlong)) :=
  SemidirectProduct.Map.matrix_shapiro (m := SemidirectProduct.Map.diag B) X.identifiesRepCol
    Y.identifiesRepRow B.diag_hasEquivariantProjection h h' b g.intertwinesAlong l (g.induced B)

end

end OAI.RepresentationTheory.Graded
