import OAI.CategoryTheory.BigradedDG.Morita.BimoduleOperations
import OAI.RepresentationTheory.Graded.MatrixCoefficients

/-!
The category of equivariant matrices and its cohomology, computed entry by entry.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable {G G' : Type} [Group G] [Group G'] {O : CoordinateRing G} {O' : CoordinateRing G'}
    {A B : Type} [Ring A] [Ring B] [_root_.Algebra ℂ A] [_root_.Algebra ℂ B]
    {F : DGAlgebra ℂ A} {T : DGAlgebra ℂ B} {ρ : RationalRep O A} {σ : RationalRep O' B}

    {I J : Type}

theorem MatrixModule.closed (X : MatrixModule O) (h : EquivariantDGA F ρ) :
    (X.cx X h.equivariantComplex).d (X.ident h.acts) = 0 := by
  apply Subtype.ext
  ext i j
  change F.d ((X.ident h.acts).val i j) = 0
  rw [X.ident_val, Matrix.one_apply]
  split
  · exact (derives_d F).unit
  · exact map_zero _

def EquivariantDGA.homCategory (h : EquivariantDGA F ρ) (L : I → MatrixModule O) :
    CategoryTheory.BigradedDG.Morita.IndexedCategory I where
  homComplex i j := CategoryTheory.BigradedDG.Cochain.bundle ((L i).cx (L j) h.equivariantComplex)
  compPair _ _ _ := (MatrixModule.product_ok _ _ _ h).pair
  assoc _ _ _ := Subtype.ext (Matrix.mul_assoc _ _ _).symm
  id i := (L i).ident h.acts
  id_degree i := (L i).unit_h h
  id_closed i := (L i).closed h
  id_comp _ _ _ := Subtype.ext (Matrix.one_mul _)
  comp_id _ _ _ := Subtype.ext (Matrix.mul_one _)

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
    {k : G' →* G} {α : RationalRep O V} {β : RationalRep O' W}

def IntertwinesAlong (k : G' →* G) (α : RationalRep O V) (β : RationalRep O' W)
    (l : V →ₗ[ℂ] W) : Prop :=
  ∀ g v, l (α (k g) v) = β g (l v)

structure IdentifiesRep (k : G' →* G) (X : MatrixModule O) (X' : MatrixModule O') where
  idx : X.indices ≃ X'.indices
  m (g : G') (i j : X.indices) : X'.m g (idx i) (idx j) = X.m (k g) i j

def IdentifiesRep.id (X : MatrixModule O) : IdentifiesRep (MonoidHom.id _) X X :=
  ⟨Equiv.refl _, fun _ _ _ => rfl⟩

namespace IdentifiesRep

variable {X Y Z : MatrixModule O} {X' Y' Z' : MatrixModule O'}
    (x : IdentifiesRep k X X') (y : IdentifiesRep k Y Y') (z : IdentifiesRep k Z Z')

def move (l : V →ₗ[ℂ] W) : X.mats Y V →ₗ[ℂ] X'.mats Y' W where
  toFun M := Matrix.of fun i j => l (M (y.idx.symm i) (x.idx.symm j))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem move_apply (l : V →ₗ[ℂ] W) (M : X.mats Y V) (i j) :
    x.move y l M (y.idx i) (x.idx j) = l (M i j) := by simp [move]

theorem move_one [DecidableEq X.indices] [DecidableEq X'.indices] (f : A →ₐ[ℂ] B) :
    x.move x f.toLinearMap (1 : Matrix X.indices X.indices A) = 1 := by
  ext i j
  obtain ⟨i, rfl⟩ := x.idx.surjective i
  obtain ⟨j, rfl⟩ := x.idx.surjective j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem move_mul (f : A →ₐ[ℂ] B) (M : Y.mats Z A) (N : X.mats Y A) :
    x.move z f.toLinearMap (M * N) = y.move z f.toLinearMap M * x.move y f.toLinearMap N := by
  ext i j
  obtain ⟨i, rfl⟩ := z.idx.surjective i
  obtain ⟨j, rfl⟩ := x.idx.surjective j
  rw [Matrix.mul_apply, ← y.idx.sum_comp]
  simp [Matrix.mul_apply]

variable {l : V →ₗ[ℂ] W} {D : Complex ℂ V} {E : Complex ℂ W}

theorem conjugateAction (h : IntertwinesAlong k α β l) (g : G') (M : X.mats Y V) :
    X'.conjugateAction Y' β g (x.move y l M) = x.move y l (X.conjugateAction Y α (k g) M) := by
  ext i j
  obtain ⟨i, rfl⟩ := y.idx.surjective i
  obtain ⟨j, rfl⟩ := x.idx.surjective j
  rw [MatrixModule.conjugateAction_apply, ← x.idx.sum_comp]
  simp only [← y.idx.sum_comp, move_apply, x.m, y.m, map_inv,
    MatrixModule.conjugateAction_apply, map_sum, map_smul, h g]

theorem mem (h : IntertwinesAlong k α β l) :
    ∀ M ∈ X.hom Y α, x.move y l M ∈ X'.hom Y' β :=
  fun M hM g => by rw [x.conjugateAction y h,hM]

theorem chainCompatible_move (h : ChainCompatible D E l) :
    ChainCompatible (Entry.cx _ _ D) (Entry.cx _ _ E) (x.move y l) :=
  Entry.chainCompatible_iff.mpr fun i j => h.comp (Entry.entry _ (y.idx.symm i) (x.idx.symm j))

def map (h : IntertwinesAlong k α β l) : X.hom Y α →ₗ[ℂ] X'.hom Y' β :=
  (x.move y l).restrict (x.mem y h)

@[simp] theorem map_val (h : IntertwinesAlong k α β l) (M : X.hom Y α) :
    (x.map y h M).val = x.move y l M.val := rfl

theorem chainCompatible (hα : EquivariantComplex D α) (hβ : EquivariantComplex E β)
    (h : IntertwinesAlong k α β l) (hl : ChainCompatible D E l) :
    ChainCompatible (X.cx Y hα) (X'.cx Y' hβ) (x.map y h) :=
  (x.chainCompatible_move y hl).restrict (X.stable Y hα) (X'.stable Y' hβ) _

end IdentifiesRep

namespace EquivariantDGA

def mapHomCategory (a : EquivariantDGA F ρ) (b : EquivariantDGA T σ)
    {L : I → MatrixModule O} {L' : J → MatrixModule O'}
    (s : I → J) (e : ∀ i, IdentifiesRep k (L i) (L' (s i)))
    {f : A →ₐ[ℂ] B} (hf : IsDGMap F T f) (h : IntertwinesAlong k ρ σ f.toLinearMap) :
    CategoryTheory.BigradedDG.Morita.DGFunctor (a.homCategory L) (b.homCategory L') where
  obj := s
  map i j := ((e i).chainCompatible (e j) a.equivariantComplex b.equivariantComplex h hf.chainCompatible).map
  map_comp _ _ := Subtype.ext (IdentifiesRep.move_mul ..)
  map_unit _ := Subtype.ext (IdentifiesRep.move_one ..)

variable (a : EquivariantDGA F ρ) (b : EquivariantDGA T σ)
    {L : I → MatrixModule O} {L' : J → MatrixModule O'}
    (s : I → J) (e : ∀ i, IdentifiesRep k (L i) (L' (s i)))
    {f : A →ₐ[ℂ] B} (hf : IsDGMap F T f) (h : IntertwinesAlong k ρ σ f.toLinearMap)

theorem mapHomCategory_entry {i j : I} (M : (L i).hom (L j) ρ) (u v) :
    ((a.mapHomCategory b s e hf h).map i j M).val ((e j).idx u) ((e i).idx v) =
      f (M.val u v) :=
  IdentifiesRep.move_apply ..

def coeff {β : RationalRep O B} (b' : EquivariantDGA T β)
    (L : I → MatrixModule O) {g : A →ₐ[ℂ] B} (hg : IsDGMap F T g)
      (m : ρ.Intertwines β g.toLinearMap) :
    CategoryTheory.BigradedDG.Morita.DGFunctor (a.homCategory L) (b'.homCategory L) :=
  a.mapHomCategory b' id (fun _ => .id _) hg m

end EquivariantDGA

end

end OAI.RepresentationTheory.Graded

/-! Tracking matrix equivalences. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable {G G' : Type} [Group G] [Group G'] {O : CoordinateRing G} {O' : CoordinateRing G'}
    {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    {α : RationalRep O U} {β : RationalRep O' V} {C : Complex ℂ U} {D : Complex ℂ V}

variable {k : G' →* G} {l : U →ₗ[ℂ] V}
    {X Y : MatrixModule O} {X' Y' : MatrixModule O'}

theorem IntertwinesAlong.co (h : IntertwinesAlong k α β l) (a : EquivariantComplex C α)
    (b : EquivariantComplex D β)
    (d : ChainCompatible C D l) : IntertwinesAlong k a.co b.co d.co := by
  intro g x
  obtain ⟨x, hx, rfl⟩ := rep x
  exact classOf_congr (h g x)

namespace IdentifiesRep

variable (x : IdentifiesRep k X X') (y : IdentifiesRep k Y Y')

theorem move_inj (i : Function.Injective l) :
    Function.Injective (x.move y l) := by
  intro M N e
  ext j k
  exact i (by rw [← x.move_apply y, ← x.move_apply y, e])

theorem move_surjective (s : Function.Surjective l) :
    Function.Surjective (x.move y l) := by
  intro M
  choose w hw using fun j k => s (M (y.idx j) (x.idx k))
  refine ⟨Matrix.of w, Matrix.ext fun j k => ?_⟩
  obtain ⟨j, rfl⟩ := y.idx.surjective j
  obtain ⟨k, rfl⟩ := x.idx.surjective k
  rw [move_apply]; exact hw j k

theorem reflect_mem (h : IntertwinesAlong k α β l) (s : Function.Surjective k)
    (i : Function.Injective l) {M : X.mats Y U}
    (e : x.move y l M ∈ X'.hom Y' β) :
    M ∈ X.hom Y α := by
  intro g
  obtain ⟨g, rfl⟩ := s g
  apply x.move_inj y i
  rw [← x.conjugateAction y h, e]

theorem map_inj (h : IntertwinesAlong k α β l) (i : Function.Injective l) :
    Function.Injective (x.map y h) :=
  fun _ _ e => Subtype.ext (x.move_inj y i (congrArg Subtype.val e))

theorem map_bijective (h : IntertwinesAlong k α β l) (s : Function.Surjective k)
    (e : Function.Bijective l) : Function.Bijective (x.map y h) := by
  refine ⟨x.map_inj y h e.1, ?_⟩
  rintro ⟨M, H⟩
  obtain ⟨M, rfl⟩ := x.move_surjective y e.2 M
  exact ⟨⟨M, x.reflect_mem y h s e.1 H⟩, Subtype.ext rfl⟩

variable (a : EquivariantComplex C α) (b : EquivariantComplex D β) (h : IntertwinesAlong k α β l)
  (d : ChainCompatible C D l)

theorem entriesOnCohomology_natural (v : Cohomology (X.cx Y a)) :
    X'.entriesOnCohomology Y' b ((x.chainCompatible y a b h d).co v) =
      x.move y d.co (X.entriesOnCohomology Y a v) := by
  obtain ⟨v, hv, rfl⟩ := rep v; rfl

theorem co_inj (r : Reductive O) (i : Function.Injective d.co) :
    Function.Injective (x.chainCompatible y a b h d).co := by
  intro u v e
  apply X.entriesOnCohomology_inj Y a r
  apply x.move_inj y i
  rw [← x.entriesOnCohomology_natural y a b h d, ← x.entriesOnCohomology_natural y a b h d, e]

theorem quasi (r : Reductive O) (r' : Reductive O')
    (s : Function.Surjective k) (q : d.map.QuasiIso) :
    (x.chainCompatible y a b h d).map.QuasiIso := by
  rw [d.quasi_iff] at q
  rw [ChainCompatible.quasi_iff]
  refine ⟨x.co_inj y a b h d r q.1, fun v => ?_⟩
  obtain ⟨M, hM⟩ := x.move_surjective y q.2 (X'.entriesOnCohomology Y' b v)
  have m : M ∈ (X.entriesOnCohomology Y a).range := by
    rw [X.entriesOnCohomology_range Y a r]
    apply x.reflect_mem y (h.co a b d) s q.1
    rw [hM]
    exact X'.entriesOnCohomology_mem Y' b v
  obtain ⟨u, rfl⟩ := m
  rw [← x.entriesOnCohomology_natural y a b h d] at hM
  exact ⟨u, X'.entriesOnCohomology_inj Y' b r' hM⟩

end IdentifiesRep

end

end OAI.RepresentationTheory.Graded

/-! The two-sided regular action. -/

namespace OAI.RepresentationTheory

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic
open Graded.Entry

variable {G : Type} [Group G] {O : CoordinateRing G}
    {K V : Type} [AddCommGroup K] [AddCommGroup V] [Module ℂ K] [Module ℂ V]

abbrev Graded.groupDiagonal (G : Type) [Group G] : G →* G × G :=
  (MonoidHom.id _).prod (MonoidHom.id _)

structure Graded.InducedAction (κ : RationalRep (O.prod O) K) (ρ : RationalRep O V)
    (e : K →ₗ[ℂ] V) :
    Prop where
  intertwinesAlong : Graded.IntertwinesAlong (Graded.groupDiagonal G) κ ρ e
  detect (k : K) (h : ∀ g, e (κ (1, g) k) = 0) : k = 0
  lift (f : G → V) (h : IsPolynomial O f) : ∃ k, ∀ g, e (κ (1, g) k) = f g

def Algebraic.RegularGroup.twoSided (r : RegularGroup O) :
    RationalRep (O.prod O) O :=
  RationalRep.pull (fun p g => p.1⁻¹ * g * p.2)
    (r.reg_mul.comp ((r.reg_mul.comp
      ((r.reg_inv.comp (IsRegular.fst.comp IsRegular.fst)).pair IsRegular.snd)).pair
      (IsRegular.snd.comp IsRegular.fst)))
    (fun _ => by simp)
    (fun _ _ _ => by simp [mul_assoc])

@[simp] theorem Algebraic.RegularGroup.ev_twoSided
    (r : RegularGroup O) (p : G × G) (f : O) (g : G) :
    ev g (r.twoSided p f) = ev (p.1⁻¹ * g * p.2) f := rfl

theorem Algebraic.RegularGroup.twoSided_germinal (r : RegularGroup O) :
    Graded.InducedAction r.twoSided (RationalRep.trivial O ℂ) (ev 1).toLinearMap where
  intertwinesAlong g f := by change ev 1 (r.twoSided (g,g) f) = ev 1 f; simp
  detect k h := ev_ext fun g => by simpa using h g
  lift f h := ⟨⟨f, IsPolynomial.scalar.mp h⟩, fun _ => by simp; rfl⟩

abbrev Graded.MatrixModule.toRow (Y : Graded.MatrixModule O) : Graded.MatrixModule (O.prod O) where
  indices := Y.indices
  matrixRep := ⟨fun p => Y.m p.1, Y.matrixRep.one', fun _ _ => Y.mul ..,
    fun i j => IsRegular.fst (Y.matrixRep.regular i j)⟩

abbrev Graded.MatrixModule.toCol (X : Graded.MatrixModule O) : Graded.MatrixModule (O.prod O) where
  indices := X.indices
  matrixRep := ⟨fun p => X.m p.2, X.matrixRep.one', fun _ _ => X.mul ..,
    fun i j => IsRegular.snd (X.matrixRep.regular i j)⟩

def Graded.MatrixModule.identifiesRepRow (Y : Graded.MatrixModule O) :
    Graded.IdentifiesRep (Graded.groupDiagonal G) Y.toRow Y :=
  ⟨Equiv.refl _, fun _ _ _ => rfl⟩

def Graded.MatrixModule.identifiesRepCol (X : Graded.MatrixModule O) :
    Graded.IdentifiesRep (Graded.groupDiagonal G) X.toCol X :=
  ⟨Equiv.refl _, fun _ _ _ => rfl⟩

namespace Graded.InducedAction
variable {κ : RationalRep (O.prod O) K} {ρ : RationalRep O V} {e : K →ₗ[ℂ] V}
    (h : InducedAction κ ρ e)

include h

theorem diag (g : G) (k : K) : e (κ (g, g) k) = ρ g (e k) := h.intertwinesAlong ..

theorem ext {k l : K} (s : ∀ g, e (κ (1, g) k) = e (κ (1, g) l)) : k = l :=
  sub_eq_zero.mp (h.detect _ fun g => by rw [map_sub, map_sub, s, sub_self])

theorem translate (g a b : G) (k : K) :
    e (κ (1, g) (κ (a, b) k)) = ρ a (e (κ (1, a⁻¹ * g * b) k)) := by
  rw [← h.diag, ← κ.mul, ← κ.mul]
  simp [mul_assoc]

variable (X Y : MatrixModule O)

def down : X.toCol.hom Y.toRow κ →ₗ[ℂ] X.hom Y ρ :=
  X.identifiesRepCol.map Y.identifiesRepRow h.intertwinesAlong

theorem down_val (M : X.toCol.hom Y.toRow κ) :
    (h.down X Y M).val = Entry.map e M.val := rfl

omit h in
theorem shifted (M : X.toCol.hom Y.toRow κ) (g : G) :
    Entry.map (κ (1, g)) M.val = right (X.m g) M.val := by
  have u := (X.toCol.mem_hom Y.toRow).mp M.2 (1, g)
  change right (X.m g) _ = left (Y.m 1) _ at u
  simpa using u.symm

theorem record (M : X.toCol.hom Y.toRow κ) (g : G) :
    Entry.map e (Entry.map (κ (1, g)) M.val) = right (X.m g) (h.down X Y M).val := by
  rw [shifted, map_right, down_val]

theorem matrix_injective : Function.Injective (h.down X Y) := by
  intro M N mn
  refine Subtype.ext (Matrix.ext fun i j => h.ext fun g => ?_)
  exact congrArg (fun T => T i j)
    ((h.record X Y M g).trans ((congrArg _ (congrArg Subtype.val mn)).trans
      (h.record X Y N g).symm))

private theorem exists_lift (B : X.hom Y ρ) :
    ∃ A : X.mats Y K, ∀ g,
      Entry.map e (Entry.map (κ (1, g)) A) = right (X.m g) B.val := by
  choose k hk using fun i j => h.lift (fun g => right (X.m g) B.val i j)
    (IsPolynomial.sum fun u _ => (IsPolynomial.scalar.mpr (X.matrixRep.regular u j)).smul (.const _))
  exact ⟨Matrix.of k, fun g => Matrix.ext fun i j => hk i j g⟩

private theorem matrix_ext {M N : X.mats Y K}
    (d : ∀ g, Entry.map e (Entry.map (κ (1, g)) M) =
            Entry.map e (Entry.map (κ (1, g)) N)) :
    M = N :=
  Matrix.ext fun i j => h.ext fun g => congrArg (fun T => T i j) (d g)

theorem matrix_surjective : Function.Surjective (h.down X Y) := by
  intro B
  obtain ⟨A, l⟩ := h.exists_lift X Y B
  have mem : A ∈ X.toCol.hom Y.toRow κ := by
    rw [MatrixModule.mem_hom]
    rintro ⟨a, b⟩
    change right (X.m b) A = left (Y.m a) _
    refine h.matrix_ext X Y (fun g => ?_)
    have t :
        Entry.map e (Entry.map (κ (1, g)) (Entry.map (κ (a, b)) A)) =
          Entry.map (ρ a) (Entry.map e (Entry.map (κ (1, a⁻¹*g*b)) A)) :=
      Matrix.ext fun _ _ => h.translate ..
    rw [map_right, map_right, map_left, map_left, t, l, l, map_right, left_right,
      ← (X.mem_hom Y).mp B.2 a, ← right_mul, ← right_mul, ← X.mul, ← X.mul]
    simp [mul_assoc]
  refine ⟨⟨A, mem⟩, Subtype.ext ?_⟩
  change Entry.map e A = B.val
  have t := l 1
  rwa [X.one, right_one, show Entry.map (κ (1, 1)) A = A from Matrix.ext fun _ _ => κ.one _] at t

theorem matrix_bijective : Function.Bijective (h.down X Y) :=
  ⟨h.matrix_injective X Y, h.matrix_surjective X Y⟩

def matrix : X.toCol.hom Y.toRow κ ≃ₗ[ℂ] X.hom Y ρ :=
  LinearEquiv.ofBijective _ (h.matrix_bijective X Y)

end Graded.InducedAction

end

end OAI.RepresentationTheory
