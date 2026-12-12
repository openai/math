import OAI.RepresentationTheory.Graded.MatrixEmbedding

/-!
Left and right action laws and balance in the middle variable lift pairings from matrix entries to
coefficient spaces.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open OAI.Algebra.BigradedComplex Algebraic
open scoped Classical TensorProduct

namespace MatrixKernel

open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.BigradedDG

attribute [local irreducible] MatrixModule.hom

variable {G H : Type} [Group G] [Group H] {O : CoordinateRing G} {P : CoordinateRing H}
    {A B C U V W : Cochain} {I : Type} {X : I → MatrixModule O} {i j k : I}

theorem EntriesGenerate.chainCompatible {U V : Type}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    {s : MatrixFamily X U} (hs : EntriesGenerate s)
    {D : Complex ℂ U} {E : Complex ℂ V} {g : U →ₗ[ℂ] V}
    (h : ∀ i k, ∀ A ∈ s i k, ∀ u v, ∃ (C : Cochain) (t : C →ₗ[ℂ] U) (c : C),
      t c = A u v ∧ ChainCompatible C.cx D t ∧ ChainCompatible C.cx E (g ∘ₗ t)) :
    ChainCompatible D E g where
  d x := hs x (p := fun x => g (D.d x) = E.d (g x)) (by simp)
    (fun _ _ a b => by simp only [map_add, a, b])
    (fun i k A hA u v => by
      obtain ⟨C, t, c, e, l, m⟩ := h i k A hA u v
      rw [← e, ← l.d]
      exact m.d c)
  grade := by
    rw [graded_iff]
    intro z x
    refine hs x (p := fun x => g (scale D.toGrading z x) = scale E.toGrading z (g x))
      (by simp) (fun _ _ a b => by simp only [map_add, a, b]) ?_
    intro i k A hA u v
    obtain ⟨C, t, c, e, l, m⟩ := h i k A hA u v
    rw [← e, ← l.grade.scale]
    exact m.grade.scale z c

variable {M N Q : I → I → Cochain}
    {p : EmbeddingFamily X M U} {q : EmbeddingFamily X N V} {z : EmbeddingFamily X Q W}

abbrev PairingFamily (M N Q : I → I → Cochain) :=
  ∀ i j k, Pairing (M j k) (N i j) (Q i k)

def RealizesPairings (p : EmbeddingFamily X M U) (q : EmbeddingFamily X N V)
    (z : EmbeddingFamily X Q W)
    (f : PairingFamily M N Q) (g : U →ₗ[ℂ] V →ₗ[ℂ] W) : Prop :=
  ∀ i j k, (p j k).RespectsPairing (q i j) (z i k) (f i j k) g

theorem RealizesPairings.isChainPairing {f : PairingFamily M N Q} {g : U →ₗ[ℂ] V →ₗ[ℂ] W}
    (h : RealizesPairings p q z f g)
    (hs : EntriesGenerate (tensorComposites (imageFamily p) (imageFamily q))) :
    IsChainPairing U.cx V.cx W.cx g := by
  rw [pair_iff]
  apply hs.chainCompatible
  rintro i k _ ⟨j, _, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ u v
  let t := (Entry.entry (tensorCx U.cx V.cx) u v).comp
    ((Entry.pair_ok (pair_tmul U.cx V.cx)).lift.comp
      ((p j k).chainCompatible.tensor (q i j).chainCompatible))

  refine ⟨.bundle (tensorCx (M j k).cx (N i j).cx), _, a ⊗ₜ[ℂ] b,
    ?_, t, ?_⟩
  · rfl
  · change ChainCompatible (tensorCx (M j k).cx (N i j).cx) W.cx _
    convert ((Entry.entry W.cx u v).comp
      ((z i k).chainCompatible.comp (pair_ok (f i j k)).lift)) using 1
    apply iff_of_eq
    refine congrArg (ChainCompatible (tensorCx (M j k).cx (N i j).cx) W.cx) ?_
    ext x y
    exact congrArg (fun M => M u v) ((lift_tensorContract g _ _).trans (h i j k x y).symm)

structure BalancedPairing (m : ScalarActions X M) (n : ScalarActions X N) (o : ScalarActions X Q)
    (f : PairingFamily M N Q) : Prop where
  left {i j k l : I} (t : ScalarIntertwiner X k l) (a : M j k) (b : N i j) :
    (f i j l).e (m.left t a) b = o.left t ((f i j k).e a b)
  right {i j k l : I} (t : ScalarIntertwiner X i j) (a : M k l) (b : N j k) :
    (f i k l).e a (n.right t b) = o.right t ((f j k l).e a b)
  middle {i j k l : I} (t : ScalarIntertwiner X j k) (a : M k l) (b : N i j) :
    (f i j l).e (m.right t a) b = (f i k l).e a (n.left t b)

def pullbackIntertwiner (d : Side) (t : ScalarIntertwiner X i j) :
    ScalarIntertwiner (pullbackSide X d) i j :=
  pullbackScalar d.projection d.regular t

theorem surjective_pullbackIntertwiner (d : Side) :
    Function.Surjective (pullbackIntertwiner (X := X) (i := i) (j := j) d) := by
  intro t
  have mem : t.val ∈ (X i).scalar (X j) := by
    rw [MatrixModule.mem_scalar]
    intro g
    obtain ⟨h, rfl⟩ := d.surjective g
    exact (MatrixModule.mem_scalar ..).mp t.2 h
  exact ⟨⟨_, mem⟩, rfl⟩

variable {α : RationalRep (O.prod O) U} {β : RationalRep (O.prod O) V}
  {γ : RationalRep (O.prod O) W}
    {m : ScalarActions X M} {n : ScalarActions X N} {o : ScalarActions X Q}
      {f : PairingFamily M N Q}
    {l d : Side}

theorem RealizesAction.left (h : RealizesAction p l d α) (s : m.Natural (matrixFamily p))
    (t : ScalarIntertwiner X j k) (a : sideMatrices X l d α i j) :
    (h.matrixEquiv i k).symm (composeLeft (S := pullbackSide X d i) (α := α)
        (pullbackIntertwiner l t) a) =
      m.left t ((h.matrixEquiv i j).symm a) := by
  have eq := s.left t ((h.matrixEquiv i j).symm a)
  unfold matrixFamily at eq
  apply (p i k).injective
  rw [eq, h.matrix_equiv_symm, h.matrix_equiv_symm]; rfl

theorem RealizesAction.right (h : RealizesAction p l d α) (s : m.Natural (matrixFamily p))
    (t : ScalarIntertwiner X i j) (a : sideMatrices X l d α j k) :
    (h.matrixEquiv i k).symm (composeRight (Z := pullbackSide X l k) (α := α)
        (pullbackIntertwiner d t) a) =
      m.right t ((h.matrixEquiv j k).symm a) := by
  have eq := s.right t ((h.matrixEquiv j k).symm a)
  unfold matrixFamily at eq
  apply (p i k).injective
  rw [eq, h.matrix_equiv_symm, h.matrix_equiv_symm]; rfl

namespace BalancedPairing

variable (r : Reductive O)
    (a : RealizesAction p .lhs d α) (sa : m.Natural (matrixFamily p))
    (b : RealizesAction q d .rhs β) (sb : n.Natural (matrixFamily q))
    (h : BalancedPairing m n o f)
    (t : FactorsThrough X .lhs d .rhs α β)

include r sa sb h

private theorem exists_component_lift (i k : I) :
    ∃ F : equivariantMatrices X (α.tensor β) i k →ₗ[ℂ] Q i k,
      ∀ j (A : (pullbackSide X d j).hom (pullbackSide X .lhs k) α)
        (B : (pullbackSide X .rhs i).hom (pullbackSide X d j) β),
        F (tensorCompose A B) = (f i j k).e ((a.matrixEquiv j k).symm A)
          ((b.matrixEquiv i j).symm B) := by
  let g (j) : (pullbackSide X d j).hom (pullbackSide X .lhs k) α →ₗ[ℂ]
      (pullbackSide X .rhs i).hom (pullbackSide X d j) β →ₗ[ℂ] Q i k :=
    (f i j k).e.compl₁₂ ((a.matrixEquiv j k).symm.toLinearMap) ((b.matrixEquiv i j).symm.toLinearMap)
  have hg : MatrixKernel.Balanced (pullbackSide X d) g := by
    intro i' j' t A B
    obtain ⟨u, rfl⟩ := surjective_pullbackIntertwiner d t
    change (f i i' k).e ((a.matrixEquiv i' k).symm (composeRight (pullbackIntertwiner d u) A))
      ((b.matrixEquiv i i').symm B) =
      (f i j' k).e ((a.matrixEquiv j' k).symm A)
        ((b.matrixEquiv i j').symm (composeLeft (pullbackIntertwiner d u) B))
    rw [a.right sa, b.left sb, h.middle]
  exact hg.lifts (r.prod r)

include t

private theorem exists_family_lift :
    ∃ F : ∀ i k, equivariantMatrices X (α.tensor β) i k →ₗ[ℂ] Q i k,
      (canonicalBimodule X (α.tensor β)).Respects o F ∧
      ∀ i j k (A : (pullbackSide X d j).hom (pullbackSide X .lhs k) α)
        (B : (pullbackSide X .rhs i).hom (pullbackSide X d j) β),
        F i k (tensorCompose A B) = (f i j k).e ((a.matrixEquiv j k).symm A)
          ((b.matrixEquiv i j).symm B) := by
  choose F hF using exists_component_lift r a sa b sb h
  refine ⟨F, ⟨?_, ?_⟩, fun i j k => hF i k j⟩
  · intro i j k u C
    induction C using (t i j).induction with
    | zero => erw [map_zero,map_zero,map_zero,map_zero]
    | add C D ih ih' => erw [map_add,map_add,map_add,map_add,ih,ih']
    | hinge l A B =>
      change F i k (composeLeft (pullbackIntertwiner .lhs u) (tensorCompose A B)) = _
      rw [composeLeft_tensorCompose, hF, hF, a.left sa, h.left]
  · intro i j k u C
    induction C using (t j k).induction with
    | zero => erw [map_zero,map_zero,map_zero,map_zero]
    | add C D ih ih' => erw [map_add,map_add,map_add,map_add,ih,ih']
    | hinge l A B =>
      change F i k (composeRight (pullbackIntertwiner .rhs u) (tensorCompose A B)) = _
      rw [composeRight_tensorCompose, hF, hF, b.right sb, h.right]

include a b

theorem transpose (x : SpansCoordinates X) (c : NaturalRealization z γ o) :
    ∃ g, RealizesPairings p q z f g ∧ IsChainPairing U.cx V.cx W.cx g ∧
      MatrixModule.EquiPair α β γ g := by
  obtain ⟨F, hF, e⟩ := exists_family_lift r a sa b sb h t
  obtain ⟨l, m, s⟩ := (canonicalRealization X _).map_universal c.realization
    ((canonicalRealization X _).universal r x) hF
  have k : RealizesPairings p q z f (TensorProduct.curry l) := by
    intro i j k A B
    have w := s i k (tensorCompose (α := α) (β := β) (S := pullbackSide X .rhs i)
      (T := pullbackSide X d j) (Z := pullbackSide X .lhs k) (a.matrixEquiv j k A) (b.matrixEquiv i j B))
    set_option backward.isDefEq.respectTransparency false in rw [canonicalRealization_apply, tensorCompose_val, map_tensorContract, LinearMap.comp_apply, e,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at w
    exact w.symm
  refine ⟨_, k, k.isChainPairing ((a.spansMatrices.tensor b.spansMatrices t).entriesGenerate r x),
      fun g u v => ?_⟩
  exact (m g (u ⊗ₜ[ℂ] v)).symm

end BalancedPairing

end MatrixKernel

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open OAI.Algebra.BigradedComplex Algebraic
open scoped Classical TensorProduct

namespace MatrixKernel

open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.BigradedDG

attribute [local irreducible] MatrixModule.hom

variable {G H : Type} [Group G] [Group H] {O : CoordinateRing G} {P : CoordinateRing H}
    {I : Type} {X : I → MatrixModule O} {i j k : I}
    {A : Type} [Ring A] [_root_.Algebra ℂ A] {F : DGAlgebra ℂ A}
    {κ : RationalRep O A} {h : EquivariantDGA F κ}
    {U V W : Cochain} {M : I → I → Cochain}

abbrev underlyingComplex (F : DGAlgebra ℂ A) : Cochain := .bundle F.toComplex

abbrev algebraHomComplex (X : I → MatrixModule O) (h : EquivariantDGA F κ) (i j : I) : Cochain :=
  MatrixEmbedding.equivariantComplex (X j) (X i) (underlyingComplex F) h.equivariantComplex

abbrev product (X : I → MatrixModule O) (h : EquivariantDGA F κ) :
    PairingFamily (algebraHomComplex X h) (algebraHomComplex X h) (algebraHomComplex X h) :=
  fun i j k => ((X i).product_ok (X j) (X k) h).pair

abbrev unit (X : I → MatrixModule O) (h : EquivariantDGA F κ) (i : I) :
    algebraHomComplex X h i i := (X i).ident (A := A) h.acts

abbrev algebraEmbedding (X : I → MatrixModule O) (h : EquivariantDGA F κ) :
    EmbeddingFamily X (algebraHomComplex X h) (underlyingComplex F) :=
  fun _ _ => MatrixEmbedding.canonicalEmbedding _ _ _ _

section actor
variable (X h)

theorem algebraEmbedding_product :
    RealizesPairings (algebraEmbedding X h) (algebraEmbedding X h) (algebraEmbedding X h)
      (MatrixKernel.product X h) (LinearMap.mul ℂ A) :=
  fun _ _ _ _ _ => rfl

theorem algebraEmbedding_unit (i) [DecidableEq (X i).indices] :
    (algebraEmbedding X h i i).matrix (unit X h i) = (1 : (X i).mats (X i) A) :=
  (X i).ident_val h.acts

theorem algebraEmbedding_hasFullImage (i j) :
    MatrixEmbedding.HasFullImage (X j) (X i) κ (algebraEmbedding X h i j) :=
  MatrixEmbedding.hasFullImage _ _ _ _

theorem algebraEmbedding_realizesAction (d : Side) :
    RealizesAction (algebraEmbedding X h) d d (pullbackAction κ d) :=
  realizesAction_diagonal (algebraEmbedding_hasFullImage X h) d

abbrev algebraBimodule (h : EquivariantDGA F κ) :
    ScalarActions X (algebraHomComplex X h) :=
  diagonal X κ

theorem algebraEmbedding_natural :
    (algebraBimodule X h).Natural (matrixFamily (algebraEmbedding X h)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

abbrev includeScalar (h : EquivariantDGA F κ) :
    ScalarIntertwiner X i j →ₗ[ℂ] algebraHomComplex X h i j :=
  (X i).includeScalar (X j) (A := A) h

theorem includeScalar_identityMatrix (i) : includeScalar X h (identityMatrix X i) = unit X h i := by
  apply Subtype.ext
  change ((X i).includeScalar (X i) h (identityMatrix X i)).val = _
  ext s t
  change algebraMap ℂ A ((identityMatrix X i).val s t) = (1 : (X i).mats (X i) A) s t
  rw [identityMatrix_val]
  simp [Matrix.one_apply]

theorem algebraHomComplex_left (t : ScalarIntertwiner X j k) (a : algebraHomComplex X h i j) :
    (algebraBimodule X h).left t a = (MatrixKernel.product X h i j k).e (includeScalar X h t) a :=
  Subtype.ext (Entry.left_matrix (A := A) t.val a.val)

theorem algebraHomComplex_right (t : ScalarIntertwiner X i j) (a : algebraHomComplex X h j k) :
    (algebraBimodule X h).right t a = (MatrixKernel.product X h i j k).e a (includeScalar X h t) :=
  Subtype.ext (Entry.right_matrix (A := A) t.val a.val)

theorem includeScalar_compose (f : ScalarIntertwiner X j k) (g : ScalarIntertwiner X i j) :
    includeScalar X h (compose f g) = (MatrixKernel.product X h i j k).e (includeScalar X h f)
      (includeScalar X h g) := by
  apply Subtype.ext
  ext s t
  change algebraMap ℂ A ((f.val * g.val) s t) =
    ((f.val.map (algebraMap ℂ A)) * (g.val.map (algebraMap ℂ A))) s t
  simp [Matrix.mul_apply]

end actor

structure BimoduleLaws (X : I → MatrixModule O) (h : EquivariantDGA F κ) {M : I → I → Cochain}
    (L : PairingFamily (algebraHomComplex X h) M M) (R : PairingFamily M
        (algebraHomComplex X h) M) : Prop where
  left_one (i j : I) (v) : (L i j j).e (unit X h j) v = v
  right_one (i j : I) (v) : (R i i j).e v (unit X h i) = v
  left_left (i j k l : I) (a b c) :
    (L i k l).e a ((L i j k).e b c) =
      (L i j l).e ((MatrixKernel.product X h j k l).e a b) c
  left_right (i j k l : I) (a b c) :
    (L i k l).e a ((R i j k).e b c) =
      (R i j l).e ((L j k l).e a b) c
  right_right (i j k l : I) (a b c) :
    (R i k l).e a ((MatrixKernel.product X h i j k).e b c) =
      (R i j l).e ((R j k l).e a b) c

namespace BimoduleLaws

variable {L : PairingFamily (algebraHomComplex X h) M M}
  {R : PairingFamily M (algebraHomComplex X h) M}
    (s : BimoduleLaws X h L R)

def scalarActions (s : BimoduleLaws X h L R) : ScalarActions X M where
  left := (L _ _ _).e ∘ₗ includeScalar X h
  right := (R _ _ _).e.flip ∘ₗ includeScalar X h
  left_identityMatrix a := by rw [LinearMap.comp_apply,includeScalar_identityMatrix,s.left_one]
  right_identityMatrix a := by rw [LinearMap.comp_apply,includeScalar_identityMatrix,LinearMap.flip_apply,s.right_one]
  left_compose f g a := by simp only [LinearMap.comp_apply,includeScalar_compose,s.left_left]
  right_compose f g a := by simp only [LinearMap.comp_apply,includeScalar_compose,LinearMap.flip_apply,s.right_right]
  left_right _ _ _ := s.left_right ..

theorem scalarActions_left (t : ScalarIntertwiner X j k) (a : M i j) :
    s.scalarActions.left t a = (L i j k).e (includeScalar X h t) a := rfl

theorem scalarActions_right (t : ScalarIntertwiner X i j) (a : M j k) :
    s.scalarActions.right t a = (R i j k).e a (includeScalar X h t) := rfl

theorem balancedPairing_left :
    BalancedPairing (algebraBimodule X h) s.scalarActions s.scalarActions L where
  left t a b := by rw [algebraHomComplex_left,s.scalarActions_left,s.left_left]
  right t a b := by rw [s.scalarActions_right,s.scalarActions_right,s.left_right]
  middle t a b := by rw [algebraHomComplex_right,s.scalarActions_left,s.left_left]

theorem balancedPairing_right :
    BalancedPairing s.scalarActions (algebraBimodule X h) s.scalarActions R where
  left t a b := by rw [s.scalarActions_left,s.scalarActions_left,s.left_right]
  right t a b := by rw [algebraHomComplex_right,s.scalarActions_right,s.right_right]
  middle t a b := by rw [s.scalarActions_right,algebraHomComplex_left,s.right_right]

private theorem chainCompatible_left (f : Pairing U V W) (a : U) (ha : a ∈ U.G 0)
    (hd : U.d a = 0) : ChainCompatible V.cx W.cx (f.e a) where
  grade _ _ hx := by simpa using f.deg ha hx
  d x := by simpa [hd] using (f.diff ha x).symm

private theorem chainCompatible_right (f : Pairing U V W) (a : V) (ha : a ∈ V.G 0)
    (hd : V.cx.d a = 0) : ChainCompatible U.cx W.cx (f.e.flip a) where
  grade _ _ hx := by simpa using f.deg hx ha
  d x := by simpa [hd] using ((pair_ok f).d x a).symm

theorem scalarActions_respectsComplex :
    s.scalarActions.RespectsComplex (fun i j => (M i j).cx) where
  left {_ j k} t := chainCompatible_left (L _ _ _) (includeScalar X h t)
    ((X j).includeScalar_gr (X k) h t) ((X j).includeScalar_d (X k) h t)
  right {i j _} t := chainCompatible_right (R _ _ _) (includeScalar X h t)
    ((X i).includeScalar_gr (X j) h t) ((X i).includeScalar_d (X j) h t)

end BimoduleLaws

structure RealizesActions (L : PairingFamily (algebraHomComplex X h) M M)
    (R : PairingFamily M (algebraHomComplex X h) M)
    (row : EntryFamily X (fun i j => M i j) V) (l : A →ₗ[ℂ] V →ₗ[ℂ] V)
    (r : V →ₗ[ℂ] A →ₗ[ℂ] V) : Prop where
  left (i j k a b) : row i k ((L i j k).e a b) =
    Entry.pair l ((algebraEmbedding X h j k).matrix a) (row i j b)
  right (i j k a b) : row i k ((R i j k).e a b) =
    Entry.pair r (row j k a) ((algebraEmbedding X h i j).matrix b)

private theorem includeScalar_val (t : ScalarIntertwiner X i j) (a b) :
    (algebraEmbedding X h i j).matrix (includeScalar X h t) a b = t.val a b • (1 : A) :=
  Algebra.algebraMap_eq_smul_one (A := A) (t.val a b)

variable {L : PairingFamily (algebraHomComplex X h) M M}
  {R : PairingFamily M (algebraHomComplex X h) M}

set_option backward.isDefEq.respectTransparency false in
theorem RealizesActions.natural {row : EntryFamily X (fun i j => M i j) V}
    {l : A →ₗ[ℂ] V →ₗ[ℂ] V} {r : V →ₗ[ℂ] A →ₗ[ℂ] V}
    (e : RealizesActions L R row l r)
    (nl : ∀ v, l 1 v = v) (nr : ∀ v, r v 1 = v)
    (s : BimoduleLaws X h L R) : s.scalarActions.Natural row where
  left t a := by
    rw [s.scalarActions_left, e.left]
    ext; simp only [Entry.pair_apply, includeScalar_val, map_smul, LinearMap.smul_apply, nl, Entry.left_apply]
  right t a := by
    rw [s.scalarActions_right, e.right]
    ext; simp only [Entry.pair_apply, includeScalar_val, map_smul, nr, Entry.right_apply]

theorem MatrixEmbedding.intertwines_left
    {A B C D E F T : Cochain} {I J K : Type} [Fintype J]
    {p : MatrixEmbedding K J A U} {q : MatrixEmbedding K J D T} {r : MatrixEmbedding J I E V}
    {s : MatrixEmbedding K I F W}
    {src : Pairing A B C} {dst : Pairing D E F} {d : T →ₗ[ℂ] V →ₗ[ℂ] W}
    {x : A ⟶ D} {u : U ⟶ T} {y : B ⟶ E} {z : C ⟶ F}
    (g : q.RespectsPairing r s dst d)
    (m : p.Intertwines q x u)
    {a b} (e : chainMap z (src.e a b) = dst.e (chainMap x a) (chainMap y b)) :
    s.matrix (chainMap z (src.e a b)) =
      Entry.pair (d ∘ₗ chainMap u) (p.matrix a) (r.matrix (chainMap y b)) := by
  rw [e, g, m.matrix_eq]
  rfl

abbrev precomposeRight (d : V →ₗ[ℂ] W →ₗ[ℂ] U) {T : Cochain} (u : T ⟶ W) :
    V →ₗ[ℂ] T →ₗ[ℂ] U :=
  d.compl₁₂ LinearMap.id (chainMap u)

theorem MatrixEmbedding.intertwines_right
    {A B C D E F T : Cochain} {I J K : Type} [Fintype J]
    {p : MatrixEmbedding J I B U} {q : MatrixEmbedding K J D V} {r : MatrixEmbedding J I E T}
    {s : MatrixEmbedding K I F W}
    {src : Pairing A B C} {dst : Pairing D E F} {d : V →ₗ[ℂ] T →ₗ[ℂ] W}
    {x : A ⟶ D} {u : U ⟶ T} {y : B ⟶ E} {z : C ⟶ F}
    (g : q.RespectsPairing r s dst d)
    (m : p.Intertwines r y u)
    {a b} (e : chainMap z (src.e a b) = dst.e (chainMap x a) (chainMap y b)) :
    s.matrix (chainMap z (src.e a b)) =
      Entry.pair (precomposeRight d u) (q.matrix (chainMap x a)) (p.matrix b) := by
  rw [e, g, m.matrix_eq]
  rfl

end MatrixKernel

end

end OAI.RepresentationTheory.Graded
