import OAI.RepresentationTheory.Graded.MatrixSystem

/-!
Realizations for individual label pairs assemble into a system of equivariant matrices compatible
with evaluation, maps and tensor splittings.
-/

open OAI.CategoryTheory.BigradedDG.SquareZero (SplitsWeight)

namespace OAI.RepresentationTheory.Graded

noncomputable section

open OAI.Algebra.BigradedComplex Algebraic
open scoped Classical TensorProduct

namespace MatrixKernel

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.BigradedDG
open Function

variable {G : Type} [Group G] {O : CoordinateRing G}
    {A B C U V W : Cochain} {I : Type} {X : I → MatrixModule O}

section pair
variable {R S T : Type} [AddCommGroup R] [AddCommGroup S] [AddCommGroup T]
    [Module ℂ R] [Module ℂ S] [Module ℂ T]
    {α : RationalRep (O.prod O) R} {β : RationalRep (O.prod O) S} {γ : RationalRep (O.prod O) T}

private theorem fst : (β.prod γ).Intertwines β (LinearMap.fst ℂ S T) := fun _ _ => rfl

private theorem snd : (β.prod γ).Intertwines γ (LinearMap.snd ℂ S T) := fun _ _ => rfl

private theorem inl : β.Intertwines (β.prod γ) (LinearMap.inl ℂ S T) :=
  fun g _ => Prod.ext rfl (map_zero (γ g)).symm

private theorem inr : γ.Intertwines (β.prod γ) (LinearMap.inr ℂ S T) :=
  fun g _ => Prod.ext (map_zero (β g)).symm rfl

private theorem unpair (i j) :
    Bijective (fun w : equivariantMatrices X (β.prod γ) i j =>
      (mapCoefficients X fst i j w,mapCoefficients X snd i j w)) := by
  constructor
  · intro a b e
    obtain ⟨h, k⟩ := Prod.mk.inj e
    exact Subtype.ext (Matrix.ext fun s t =>
      Prod.ext (congrArg (fun w => w.val s t) h) (congrArg (fun w => w.val s t) k))
  · rintro ⟨a, b⟩
    exact ⟨mapCoefficients X (inl (β := β) (γ := γ)) i j a + mapCoefficients X
        (inr (β := β) (γ := γ)) i j b, Prod.ext
      (Subtype.ext (Matrix.ext fun s t => add_zero (a.val s t)))
      (Subtype.ext (Matrix.ext fun s t => zero_add (b.val s t)))⟩

theorem pair_bijective_iff (r : Reductive O) (x : SpansCoordinates X)
    {f : R →ₗ[ℂ] S} {g : R →ₗ[ℂ] T} (a : α.Intertwines β f) (b : α.Intertwines γ g) :
    Bijective (fun v => (f v, g v)) ↔
      ∀ i j, Bijective (fun v => (mapCoefficients X a i j v, mapCoefficients X b i j v)) := by
  have p : α.Intertwines (β.prod γ) (f.prod g) := fun _ _ => Prod.ext (a _ _) (b _ _)
  exact (bijective_iff r x p).trans (forall_congr' fun i => forall_congr' fun j =>
    ((unpair i j).of_comp_iff' (mapCoefficients X p i j)).symm)

end pair

attribute [local irreducible] MatrixModule.hom

namespace MatrixEmbedding.HasFullImage

variable {α : RationalRep O U} {Z S : MatrixModule O} {p : MatrixEmbedding Z.indices S.indices A U}
    (h : HasFullImage Z S α p)
    (r : Reductive O) (a : EquivariantComplex U.cx α)

def cohomologyMap : Morita.Cohomology A →ₗ[ℂ] S.hom Z a.co :=
  ((S.entriesOnCohomology Z a).codRestrict _ (S.entriesOnCohomology_mem Z a)) ∘ₗ
    (h.chainCompatible a).co

theorem cohomologyMap_entry (v) (s t) :
    (h.cohomologyMap a v).val s t = Morita.CohomologyMap.ofMap (p.entry s t) v := by
  obtain ⟨w, hw, rfl⟩ := A.surj v
  rfl

include r in
theorem cohomologyMap_bijective : Bijective (h.cohomologyMap a) := by
  have b :
      Bijective ((S.entriesOnCohomology Z a).codRestrict _ (S.entriesOnCohomology_mem Z a)) := by
    constructor
    · intro v w e
      exact S.entriesOnCohomology_inj Z a r (congrArg Subtype.val e)
    · rintro ⟨M, m⟩
      rw [← S.entriesOnCohomology_range Z a r] at m
      obtain ⟨v, e⟩ := m
      exact ⟨v, Subtype.ext e⟩
  exact b.comp (QuasiIso.bij (h.chainCompatible a) h.matrixEquiv.bijective).bij_co

end MatrixEmbedding.HasFullImage

theorem equivariant_cohomology {α : RationalRep O U} {β : RationalRep O V}
    (a : EquivariantComplex U.cx α) (b : EquivariantComplex V.cx β)
    {f : U ⟶ V} (e : α.Intertwines β (chainMap f)) :
    a.co.Intertwines b.co (mapH f).map := by
  intro g v
  obtain ⟨v, hv, rfl⟩ := U.surj v
  exact classOf_congr (e g v)

theorem MatrixEmbedding.HasFullImage.cohomologyMap_natural
    {α : RationalRep O U} {β : RationalRep O V} {Z S : MatrixModule O}
    {p : MatrixEmbedding Z.indices S.indices A U} {q : MatrixEmbedding Z.indices S.indices B V}
    {f : A ⟶ B} {g : U ⟶ V}
    (hp : MatrixEmbedding.HasFullImage Z S α p) (hq : MatrixEmbedding.HasFullImage Z S β q)
    (e : p.Intertwines q f g)
    (a : EquivariantComplex U.cx α) (b : EquivariantComplex V.cx β)
      (m : α.Intertwines β (chainMap g)) (v) :
    hq.cohomologyMap b (Morita.CohomologyMap.ofMap f v) = S.coeff Z (equivariant_cohomology a b m)
      (hp.cohomologyMap a v) := by
  apply Subtype.ext; ext s t
  change _ = Morita.CohomologyMap.ofMap g ((hp.cohomologyMap a v).val s t)
  rw [hp.cohomologyMap_entry, hq.cohomologyMap_entry, ← SquareZero.hm_comp, ← SquareZero.hm_comp, e]

private theorem bijective_iff_of_equiv {J K L M : Type}
    {f : J → L} {g : K → M} {x : J → K} {y : L → M}
    (bx : Bijective x) (by' : Bijective y) (e : ∀ v, y (f v) = g (x v)) :
    Bijective g ↔ Bijective f := by
  rw [← bx.of_comp_iff g, ← show y ∘ f = g ∘ x from funext e, by'.of_comp_iff']

namespace RealizesAction

variable {α : RationalRep (O.prod O) U} {β : RationalRep (O.prod O) V}
  {γ : RationalRep (O.prod O) W}
    {M N T : I → I → Cochain}
    {p : EmbeddingFamily X M U} {q : EmbeddingFamily X N V} {s : EmbeddingFamily X T W}
    (hp : RealizesAction p .lhs .rhs α) (hq : RealizesAction q .lhs .rhs β)
      (hs : RealizesAction s .lhs .rhs γ)
    (r : Reductive O) (x : SpansCoordinates X)
    (a : EquivariantComplex U.cx α) (b : EquivariantComplex V.cx β) (c : EquivariantComplex W.cx γ)
    {g : U ⟶ V} (m : α.Intertwines β (chainMap g))
    {f : ∀ i j, M i j ⟶ N i j}
    (e : ∀ i j, (p i j).Intertwines (q i j) (f i j) g)

include hp r x a

include hq b m e in
theorem quasiIso_iff :
    CochainMap.QuasiIso g ↔ ∀ i j, CochainMap.QuasiIso (f i j) := by
  simp only [SquareZero.hm_quasiIso]
  exact (bijective_iff r x (equivariant_cohomology a b m)).trans
    (forall_congr' fun i => forall_congr' fun j =>
      bijective_iff_of_equiv ((hp.hasFullImage i j).cohomologyMap_bijective (r.prod r) a)
        ((hq.hasFullImage i j).cohomologyMap_bijective (r.prod r) b)
        ((hp.hasFullImage i j).cohomologyMap_natural (hq.hasFullImage i j) (e i j) a b m))

include hq hs b c m e in
theorem pair_quasiIso_iff {k : U ⟶ W} (m' : α.Intertwines γ (chainMap k))
    {f' : ∀ i j, M i j ⟶ T i j}
    (e' : ∀ i j, (p i j).Intertwines (s i j) (f' i j) k) :
    SquareZero.HomologyProduct g k ↔ ∀ i j, SquareZero.HomologyProduct (f i j) (f' i j) :=
  (pair_bijective_iff r x (equivariant_cohomology a b m) (equivariant_cohomology a c m')).trans
    (forall_congr' fun i => forall_congr' fun j =>
      bijective_iff_of_equiv ((hp.hasFullImage i j).cohomologyMap_bijective (r.prod r) a)
        (((hq.hasFullImage i j).cohomologyMap_bijective (r.prod r) b).prodMap
          ((hs.hasFullImage i j).cohomologyMap_bijective (r.prod r) c))
        (fun v => Prod.ext
          ((hp.hasFullImage i j).cohomologyMap_natural (hq.hasFullImage i j) (e i j) a b m v)
          ((hp.hasFullImage i j).cohomologyMap_natural (hs.hasFullImage i j) (e' i j) a c m' v)))

omit hp r x a in
private theorem map_weightProjection {Y Z : Cochain} (l : Y ⟶ Z) (d : Degree) (v) :
    Morita.CohomologyMap.ofMap l (Y.coh.cx.proj d v) = Z.coh.cx.proj d
      (Morita.CohomologyMap.ofMap l v) :=
  (chainCompatible_map l).graded_co.proj _ _

theorem depth_iff (n : ℤ) :
    Morita.VanishesBelow U n ↔ ∀ i j, Morita.VanishesBelow (M i j) n := by
  constructor
  · intro h i j d hd v hv
    apply ((hp.hasFullImage i j).cohomologyMap_bijective (r.prod r) a).injective
    apply Subtype.ext; ext s t
    rw [MatrixEmbedding.HasFullImage.cohomologyMap_entry,
        MatrixEmbedding.HasFullImage.cohomologyMap_entry, map_zero]
    exact h hd ((Morita.CohomologyMap.ofMap _).map_degree hv)
  · intro h d hd v hv
    suffices e : ∀ w : Morita.Cohomology U, U.coh.cx.proj d w = 0 from
      let ⟨w, hw⟩ := hv; hw.symm.trans (e w)
    intro w
    induction w using x.pair_induction r a.co with
    | zero => rw [map_zero]
    | add _ _ u v => rw [map_add,u,v,add_zero]
    | entry i j M₀ s t =>
      obtain ⟨v, rfl⟩ := ((hp.hasFullImage i j).cohomologyMap_bijective (r.prod r) a).surjective M₀
      have hz : (M i j).coh.cx.proj d v = 0 :=
        h i j hd ⟨v, rfl⟩
      rw [MatrixEmbedding.HasFullImage.cohomologyMap_entry, ← map_weightProjection, hz, map_zero]

end RealizesAction

end MatrixKernel

end

end OAI.RepresentationTheory.Graded

/-! ## Detecting germinality by matrices -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open OAI.Algebra.BigradedComplex Algebraic
open scoped Classical TensorProduct

namespace MatrixKernel

open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.BigradedDG

attribute [local irreducible] MatrixModule.hom

variable {G H : Type} [Group G] [Group H] {O : CoordinateRing G} {P : CoordinateRing H}
    {A B C U V W : Cochain} {I : Type} {X : I → MatrixModule O} {i j k : I}

section

variable {U V : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V]
    {α : RationalRep (O.prod O) U} {β : RationalRep O V}
    {f : U →ₗ[ℂ] V} (a : IntertwinesAlong (groupDiagonal G) α β f)

def restrictDiagonal (X : I → MatrixModule O) (a : IntertwinesAlong (groupDiagonal G) α β f)
    (i j : I) :
    equivariantMatrices X α i j →ₗ[ℂ] diagonalMatrices X β i j :=
  (X i).identifiesRepCol.map (X j).identifiesRepRow a

variable (r : Reductive O) (x : SpansCoordinates X)
include r x

theorem eq_zero_of_diagonal (h : ∀ i j, Function.Injective (restrictDiagonal X a i j))
    (u : U) (hu : ∀ g, f (α (1, g) u) = 0) : u = 0 := by
  let S : Submodule ℂ U := ⨅ p : G × G, (f ∘ₗ α p).ker
  have mem (u) : u ∈ S ↔ ∀ p, f (α p u) = 0 := Submodule.mem_iInf _
  have su : u ∈ S := by
    rw [mem]
    rintro ⟨p, q⟩
    rw [show (p, q) = groupDiagonal G p * (1, p⁻¹*q) by
          change _ = (p*1, p*(p⁻¹*q)); simp,
        α.mul, a, hu, map_zero]
  have stable : α.Stable S := by
    intro p u hu
    rw [mem] at hu ⊢
    intro q
    rw [← α.mul]; exact hu _
  obtain ⟨e, he, hs, hi⟩ := exists_equivariant_projection (r.prod r) stable
  have zero (u : U) : e u = 0 := by
    induction u using x.pair_induction r α with
    | zero => simp
    | add u v a b => rw [map_add,a,b,add_zero]
    | entry i j A s t =>
      suffices mapCoefficients X he i j A = 0 from congrArg (fun A => A.val s t) this
      apply h i j
      rw [map_zero]
      apply Subtype.ext
      ext s t
      change f (e (A.val s t)) = 0
      simpa using (mem _).mp (hs (A.val s t)) 1
  rw [← hi u su, zero]

theorem exists_diagonal_lift (h : ∀ i j, Function.Surjective (restrictDiagonal X a i j))
    (F : G → V) (hF : IsPolynomial O F) :
    ∃ u, ∀ g, f (α (1, g) u) = F g := by
  apply x.coefficient_induction hF
  · exact ⟨0, by simp⟩
  · rintro F F' ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u+v, by simp [hu, hv]⟩
  intro i s t v
  suffices ∀ B : Matrix Unit (X i).indices V,
      ∃ A : Matrix Unit (X i).indices U, ∀ g,
        Entry.map f (Entry.map (α (1, g)) A) = Entry.right ((X i).m g) B by
    obtain ⟨A, hA⟩ := this (Matrix.single () s v)
    refine ⟨A () t, fun g => ?_⟩
    simpa [Entry.right_apply, Matrix.single_apply] using
      congrArg (fun M => M () t) (hA g)
  intro B
  induction B using (x.rows r (X i) β).induction with
  | zero => exact ⟨0, by simp⟩
  | add B C ih ih' =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨D, hD⟩ := ih'
    exact ⟨A+D, fun g => by rw [map_add, map_add, hA, hD, map_add]⟩
  | atom j B t =>
    obtain ⟨A, rfl⟩ := h i j B
    refine ⟨Entry.left t A.val, fun g => ?_⟩
    erw [Entry.map_left, Entry.map_left, InducedAction.shifted (X i) (X j) A,
      Entry.map_right, Entry.left_right]
    rfl

theorem inducedAction_iff_bijective :
    InducedAction α β f ↔ ∀ i j, Function.Bijective (restrictDiagonal X a i j) :=
  ⟨fun h i j => h.matrix_bijective (X i) (X j),
   fun h => ⟨a, eq_zero_of_diagonal a r x (fun i j => (h i j).1),
     exists_diagonal_lift a r x (fun i j => (h i j).2)⟩⟩

end

theorem inducedAction_iff (r : Reductive O) (x : SpansCoordinates X)
    {M N : I → I → Cochain} {p : EmbeddingFamily X M U} {q : EmbeddingFamily X N V}
    {α : RationalRep (O.prod O) U} {β : RationalRep O V}
    (hp : RealizesAction p .lhs .rhs α)
    (hq : ∀ i j, MatrixEmbedding.HasFullImage (X j) (X i) β (q i j))
    {g : U ⟶ V} (a : IntertwinesAlong (groupDiagonal G) α β (chainMap g))
    {f : ∀ i j, M i j ⟶ N i j}
    (e : ∀ i j, (p i j).Intertwines (q i j) (f i j) g) :
    InducedAction α β (chainMap g) ↔ ∀ i j, Function.Bijective (chainMap (f i j)) := by
  rw [inducedAction_iff_bijective a r x]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have h :
      restrictDiagonal X a i j ∘ (hp.matrixEquiv i j) = (hq i j).matrixEquiv ∘ chainMap (f i j) :=
    funext fun v => Subtype.ext ((e i j).matrix_eq v).symm
  erw [← Function.Bijective.of_comp_iff _ (hp.matrixEquiv i j).bijective, h,
      (hq i j).matrixEquiv.bijective.of_comp_iff']

end MatrixKernel

end

end OAI.RepresentationTheory.Graded

/-! ## Recovering kernels -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open OAI.Algebra.BigradedComplex Algebraic
open scoped Classical TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.DG OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.SquareZero hiding SplitsWeight

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
    {G : Type} [Group G] {O : CoordinateRing G} {L : SlotSystem J}
    {D : TensorCoefficients J} {α : D.Action L O} {P : MatrixLabels L O}
    {x y z a b : J} {f : x ⟶ y} {p : x ⟶ a} {q : x ⟶ b}

local notation "A" => α.matrixDiagram P

attribute [local irreducible] MatrixModule.hom

theorem MatrixKernel.exists_familyRealization (ds : CompleteLabels P) {s : ExtensionData A}
    (h : Laws s) :
    ∃ K, Nonempty (FamilyRealization K s) := by
  have r (x : J) (d : Bool) :
      BimoduleLaws (P.matrixModules x) (α.equivariantDGA x) (s.left d x) (s.right d x) :=
    ⟨h.left_one d x, h.right_one d x, h.left_left d x,
     h.left_right d x, h.right_right d x⟩
  choose U β b p e using fun x d =>
    (r x d).exists_actionRealization (ds.reductive x) (ds.spansCoordinates x)
  exact ⟨⟨U, β, fun x d => (e x d).1, b, fun x d => (e x d).2.2⟩,
    ⟨⟨fun d x => p x d, fun d x => (e x d).2.1⟩⟩⟩

namespace MatrixKernel.FamilyRealization

variable {K : KernelFamily α} {s : ExtensionData (α.matrixDiagram P)}
    (B : FamilyRealization K s) (ds : CompleteLabels P) (h : Laws s)

include h in
theorem realizesActions_face (x : J) :
    RealizesActions (h := α.equivariantDGA x) (X := P.matrixModules x)
      (V := underlyingChain (D.dg x))
      (s.left false x) (s.right false x)
      (fun i j => (coefficientEmbedding α P i j).matrix ∘ₗ chainMap (s.augmentation x i j))
      (LinearMap.mul ℂ (D.A x)) (LinearMap.mul ℂ (D.A x)) where
  left i j k u v :=
    (congrArg (coefficientEmbedding α P i k).matrix (h.augmentation_left x i j k u v)).trans
      (coefficientEmbedding_respectsPairing α P i j k u (s.augmentation x i j v))
  right i j k u v :=
    (congrArg (coefficientEmbedding α P i k).matrix (h.augmentation_right x i j k u v)).trans
      (coefficientEmbedding_respectsPairing α P i j k (s.augmentation x j k u) v)

include ds h in
theorem exists_eval (x : J) :
    ∃ g : K.obj x false ⟶ underlyingChain (D.dg x),
      (∀ i j, (B.matrixEmbedding false x i j).Intertwines (coefficientEmbedding α P i j)
          (s.augmentation x i j) g) ∧
      IntertwinesAlong (groupDiagonal _) (K.act x false) (α.act x) (chainMap g) ∧
      (∀ v t, chainMap g ((K.bimoduleActions x false).left v t) = v *
          (show D.A x from chainMap g t)) ∧
      (∀ t v, chainMap g ((K.bimoduleActions x false).right t v) = (show D.A x from chainMap g t) *
          v) := by
  obtain ⟨g, e, l, r⟩ := (B.actionRealization false x).transpose
    (ds.reductive x) (ds.spansCoordinates x) (realizesActions_face h x)
    (fun v : D.A x => one_mul v) (fun v : D.A x => mul_one v)
  exact ⟨g, e, (B.actionRealization false x).naturalRealization.intertwinesAlong
    (ds.reductive x) (ds.spansCoordinates x) e _ (regular_diagonal _) (algebraEmbedding_hasFullImage _ _), l, r⟩

abbrev reindexed (hf : Active f) (d : Bool) :
    EmbeddingFamily (P.matrixModules x) (fun i j => s.component d y (P.tag f i) (P.tag f j))
      (K.obj y d) :=
  fun i j => (B.matrixEmbedding d y (P.tag f i) (P.tag f j)).reindex
    (mapIndex (maps_label α P hf j)) (mapIndex (maps_label α P hf i))

abbrev reindexedMap (s : ExtensionData A) (hf : Active f) (d : Bool) (i j : P.Label x) :=
  s.map d hf (maps_label α P hf i) (maps_label α P hf j)

include h in
theorem realizesActions_map (hf : Active f) (d : Bool) :
    RealizesActions (h := α.equivariantDGA x) (X := P.matrixModules x) (V := K.obj y d)
      (s.left d x) (s.right d x)
      (fun i j => (B.reindexed hf d i j).matrix ∘ₗ chainMap (reindexedMap s hf d i j))
      ((K.bimoduleActions y d).left ∘ₗ chainMap (D.chainDiagram.map hf))
      ((K.bimoduleActions y d).right.compl₁₂ LinearMap.id (chainMap (D.chainDiagram.map hf))) := by
  let lab := maps_label α P hf
  constructor
  · intro i j k u v
    exact MatrixEmbedding.intertwines_left
      (((B.actionRealization d y).left _ _ _).reindex
        (mapIndex (lab k)) (mapIndex (lab j)) (mapIndex (lab i)))
      (coefficientEmbedding_map (lab j) (lab k)).intertwines
      (h.map_left d hf (lab i) (lab j) (lab k) u v)
  · intro i j k u v
    exact MatrixEmbedding.intertwines_right
      (((B.actionRealization d y).right _ _ _).reindex
        (mapIndex (lab k)) (mapIndex (lab j)) (mapIndex (lab i)))
      (coefficientEmbedding_map (lab i) (lab j)).intertwines
      (h.map_right d hf (lab i) (lab j) (lab k) u v)

include ds h in
theorem exists_map (hf : Active f) (d : Bool) :
    ∃ g : K.obj x d ⟶ K.obj y d,
      (∀ {i j i' j'} (I : Mapped A hf i i') (J' : Mapped A hf j j'),
        (B.matrixEmbedding d x i j).IntertwinesAlong (B.matrixEmbedding d y i' j')
          (s.map d hf I J') g (mapIndex J') (mapIndex I)) ∧
      IntertwinesAlong (L.pull2 hf) (K.act x d) (K.act y d) (chainMap g) ∧
      (K.bimoduleActions x d).Tracks (K.bimoduleActions y d) (D.map hf) (D.map hf)
        (chainMap g) := by
  obtain ⟨g, e, l, r⟩ := (B.actionRealization d x).transpose
    (ds.reductive x) (ds.spansCoordinates x) (B.realizesActions_map h hf d)
    (fun v => show (K.bimoduleActions y d).left (D.map hf 1) v = v by
      rw [map_one, BimoduleActions.left_one])
    (fun v => show (K.bimoduleActions y d).right v (D.map hf 1) = v by
      rw [map_one, BimoduleActions.right_one])
  refine ⟨g, ?_, ?_, l, r⟩
  · intro i j i' j' I J'
    obtain rfl := mapped_label_eq I
    obtain rfl := mapped_label_eq J'
    exact e i j
  · apply (B.actionRealization d x).naturalRealization.intertwinesAlong
      (ds.reductive x) (ds.spansCoordinates x) e _ (regular_pullback O L hf)
    intro i j
    exact realizesComponent_reindexed (maps_label α P hf i) (maps_label α P hf j)
      ((B.actionRealization d y).hasFullImage _ _)

variable {d l r : Bool}

abbrev tensorEmbedding (c : Cuts p q) (l r : Bool) :
    EmbeddingFamily (P.matrixModules x)
      (fun i j => s.component l a (P.tag p i) (P.tag p j) ⊗ s.component r b (P.tag q i) (P.tag q j))
      (K.obj a l ⊗ K.obj b r) :=
  fun i j => ((B.matrixEmbedding l a _ _).tensor (B.matrixEmbedding r b _ _)).reindex
    (splitIndex (splits_label α P c j)) (splitIndex (splits_label α P c i))

abbrev splitMap (s : ExtensionData A) (c : Cuts p q) (δ : SplitsWeight d l r) (i j : P.Label x) :=
  s.split δ c (splits_label α P c i) (splits_label α P c j)

section
variable (K) (c : Cuts p q) (l r : Bool)

abbrev leftTensorAction : D.A x →ₗ[ℂ] (K.obj a l ⊗[ℂ] K.obj b r) →ₗ[ℂ] (K.obj a l ⊗[ℂ] K.obj b r) :=
  tensorPair (D.dg b).toGrading (K.obj a l).cx.toGrading
    (K.bimoduleActions a l).left (K.bimoduleActions b r).left ∘ₗ chainMap (D.chainDiagram.split c)

abbrev rightTensorAction :
    (K.obj a l ⊗[ℂ] K.obj b r) →ₗ[ℂ] D.A x →ₗ[ℂ] (K.obj a l ⊗[ℂ] K.obj b r) :=
  (tensorPair (K.obj b r).cx.toGrading (D.dg a).toGrading
    (K.bimoduleActions a l).right (K.bimoduleActions b r).right).compl₁₂ LinearMap.id (chainMap (D.chainDiagram.split c))

private theorem split_one (D : TensorCoefficients J) (c : Cuts p q) :
    chainMap (D.chainDiagram.split c) (1 : D.A x) = (1 : D.A a) ⊗ₜ[ℂ] (1 : D.A b) :=
  map_one (D.split c)

theorem leftTensorAction_one (v) : leftTensorAction K c l r 1 v = v := by
  induction v with
  | add _ _ h k => rw [map_add,h,k]
  | tmul =>
    unfold leftTensorAction
    erw [LinearMap.comp_apply, split_one, tensor_left _ _ (D.dg b).one_mem, signElement_zero,
        RationalRep.one,
      BimoduleActions.left_one, BimoduleActions.left_one]

theorem rightTensorAction_one (v) : rightTensorAction K c l r v 1 = v := by
  induction v with
  | add => simp [*]
  | tmul =>
    unfold rightTensorAction
    erw [LinearMap.compl₁₂_apply, split_one, tensor_right _ _ (D.dg a).one_mem,
      signElement_zero, RationalRep.one, BimoduleActions.right_one, BimoduleActions.right_one]

end

include h in
set_option maxRecDepth 1536 in
theorem realizesActions_split (c : Cuts p q) (δ : SplitsWeight d l r) :
    RealizesActions (h := α.equivariantDGA x) (X := P.matrixModules x) (V := K.obj a l ⊗ K.obj b r)
      (s.left d x) (s.right d x)
      (fun i j => (B.tensorEmbedding c l r i j).matrix ∘ₗ chainMap (splitMap s c δ i j))
      (leftTensorAction K c l r) (rightTensorAction K c l r) := by
  let lab := splits_label α P c
  constructor
  · intro i j k u v
    exact MatrixEmbedding.intertwines_left
      ((((B.actionRealization l a).left _ _ _).tensor ((B.actionRealization r b).left _ _ _)).reindex
        (splitIndex (lab k)) (splitIndex (lab j)) (splitIndex (lab i)))
      (coefficientEmbedding_split (lab j) (lab k)).intertwines
      (h.split_left δ c (lab i) (lab j) (lab k) u v)
  · intro i j k u v
    exact MatrixEmbedding.intertwines_right
      ((((B.actionRealization l a).right _ _ _).tensor ((B.actionRealization r b).right _ _ _)).reindex
        (splitIndex (lab k)) (splitIndex (lab j)) (splitIndex (lab i)))
      (coefficientEmbedding_split (lab i) (lab j)).intertwines
      (h.split_right δ c (lab i) (lab j) (lab k) u v)

include ds h in
theorem exists_split (c : Cuts p q) (δ : SplitsWeight d l r) :
    ∃ g : K.obj x d ⟶ K.obj a l ⊗ K.obj b r,
      (∀ {i j i' j' i'' j''} (I : SplitLabels A c i i' i'') (J' : SplitLabels A c j j' j''),
        (B.matrixEmbedding d x i j).IntertwinesAlong ((B.matrixEmbedding l a i' j').tensor
            (B.matrixEmbedding r b i'' j''))
          (s.split δ c I J') g (splitIndex J') (splitIndex I)) ∧
      IntertwinesAlong (MonoidHom.id _) (K.act x d) (L.tensorAct c (K.act a l) (K.act b r))
        (chainMap g) ∧
      (∀ v t, chainMap g ((K.bimoduleActions x d).left v t) = leftTensorAction K c l r v
          (chainMap g t)) ∧
      (∀ t v, chainMap g ((K.bimoduleActions x d).right t v) = rightTensorAction K c l r
          (chainMap g t) v) := by
  obtain ⟨g, e, l', r'⟩ := (B.actionRealization d x).transpose
    (ds.reductive x) (ds.spansCoordinates x) (B.realizesActions_split h c δ)
    (leftTensorAction_one K c l r) (rightTensorAction_one K c l r)
  refine ⟨g, ?_, ?_, l', r'⟩
  · intro i j i' j' i'' j'' I J'
    obtain ⟨rfl, rfl⟩ := split_labels_eq I
    obtain ⟨rfl, rfl⟩ := split_labels_eq J'
    exact e i j
  · apply (B.actionRealization d x).naturalRealization.intertwinesAlong (ds.reductive x)
      (ds.spansCoordinates x) e _ IsRegular.id
    intro i j
    exact realizesComponent_tensor (splits_label α P c i) (splits_label α P c j)
      ((B.actionRealization l a).hasFullImage _ _) ((B.actionRealization r b).hasFullImage _ _)

include B ds h in
theorem exists_diagramRealization :
    ∃ T, Nonempty (DiagramRealization T s) := by
  let T : KernelDiagram α := {
    toKernelFamily := K
    map hf d := (B.exists_map ds h hf d).choose
    act_map hf d := (B.exists_map ds h hf d).choose_spec.2.1
    bimoduleActions_map hf d := (B.exists_map ds h hf d).choose_spec.2.2
    split c _ _ _ w := (B.exists_split ds h c (toSquareZeroSplit w)).choose
    act_split c _ _ _ w := (B.exists_split ds h c (toSquareZeroSplit w)).choose_spec.2.1
    left_split c _ _ _ w := (B.exists_split ds h c (toSquareZeroSplit w)).choose_spec.2.2.1
    right_split c _ _ _ w := (B.exists_split ds h c (toSquareZeroSplit w)).choose_spec.2.2.2
    eval x := (B.exists_eval ds h x).choose
    along_eval x := (B.exists_eval ds h x).choose_spec.2.1
    left_eval x := (B.exists_eval ds h x).choose_spec.2.2.1
    right_eval x := (B.exists_eval ds h x).choose_spec.2.2.2 }
  exact ⟨T, ⟨{
    toFamilyRealization := B
    map d _ _ _ hf := (B.exists_map ds h hf d).choose_spec.1
    split δ _ _ _ _ _ c := (B.exists_split ds h c δ).choose_spec.1
    face x := (B.exists_eval ds h x).choose_spec.1
  }⟩⟩

end MatrixKernel.FamilyRealization

theorem MatrixKernel.exists_systemRealization (ds : CompleteLabels P) {s : ExtensionData A}
    (h : Laws s) :
    ∃ K, Nonempty (SystemRealization K s) := by
  obtain ⟨_, ⟨b⟩⟩ := MatrixKernel.exists_familyRealization ds h
  obtain ⟨_, ⟨B⟩⟩ := b.exists_diagramRealization ds h
  exact ⟨B.kernelSystem ds h, ⟨B⟩⟩

theorem MatrixKernel.exists_kernelSystem (ds : CompleteLabels P) (s : Extension A) :
    ∃ K : KernelSystem α, ∃ f : (K.matrixSystem P).Hom s, ∀ d x i j, Function.Bijective
      (f.app d x i j) := by
  obtain ⟨K, ⟨B⟩⟩ := MatrixKernel.exists_systemRealization ds s.laws
  exact ⟨K, (K.matrixLaws P).iso B⟩

/-- Regularity of charge zero. -/
theorem MatrixKernel.SystemRealization.regular_iff (ds : CompleteLabels P) {K : KernelSystem α}
    {s : ExtensionData A} (B : SystemRealization K s) :
    K.Regular ↔ BijectiveFace s :=
  forall_congr' fun x =>
    inducedAction_iff (ds.reductive x) (ds.spansCoordinates x)
      (B.actionRealization false x).toRealizesAction (algebraEmbedding_hasFullImage
          (P.matrixModules x) (α.equivariantDGA x))
      (K.intertwinesAlong_eval x) (B.face x)

theorem KernelSystem.regular_iff (K : KernelSystem α) (ds : MatrixKernel.CompleteLabels P) :
    K.Regular ↔ BijectiveFace (K.matrixSystem P).toExtensionData :=
  (K.matrixLaws P).regular_iff ds

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open OAI.Algebra.BigradedComplex Algebraic
open scoped Classical TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.DG OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.BigradedDG.SquareZero hiding SplitsWeight

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
    {G : Type} [Group G] {O : CoordinateRing G} {L : SlotSystem J}
    {D : TensorCoefficients J} {α : D.Action L O} {P : MatrixLabels L O}
    {x y z a b : J} {f : x ⟶ y} {p : x ⟶ a} {q : x ⟶ b}

attribute [local irreducible] MatrixModule.hom

namespace MatrixKernel.Reindex

variable (hf : Active f) (e : Function.Bijective (L.targetSlot hf))

def inverse (hf : Active f) (e : Function.Bijective (L.targetSlot hf)) :
    (L.slotsAt x → G) × (L.slotsAt x → G) →* (L.slotsAt y → G) × (L.slotsAt y → G) :=
  let k := (Equiv.ofBijective _ e).symm
  MonoidHom.prodMap (preHom k) (preHom k)

theorem inverse_regular (O : CoordinateRing G) :
    IsRegular (doubles O (L.slotsAt x)) (doubles O (L.slotsAt y)) (inverse hf e) :=
  have h : IsRegular (powers O (L.slotsAt x)) (powers O (L.slotsAt y))
      (preHom (Equiv.ofBijective _ e).symm) :=
    IsRegular.pi fun _ => IsRegular.eval _ _
  (h.comp IsRegular.fst).pair (h.comp IsRegular.snd)

theorem pull_inverse (g) : L.pull2 hf (inverse (G := G) hf e g) = g := by
  let k := Equiv.ofBijective _ e
  exact Prod.ext
    (funext fun i => congrArg g.1 (k.symm_apply_apply i))
    (funext fun i => congrArg g.2 (k.symm_apply_apply i))

theorem inverse_pull (g) : inverse (G := G) hf e (L.pull2 hf g) = g := by
  let k := Equiv.ofBijective _ e
  exact Prod.ext
    (funext fun i => congrArg g.1 (k.apply_symm_apply i))
    (funext fun i => congrArg g.2 (k.apply_symm_apply i))

end MatrixKernel.Reindex

namespace MatrixKernel.SystemRealization

variable {K : KernelSystem α} {s : ExtensionData (α.matrixDiagram P)}
    (B : SystemRealization K s) (ds : CompleteLabels P)
    (hf : Active f) (e : Function.Bijective (L.targetSlot hf))
    (c : Cuts p q)

open Reindex

abbrev reindexedAction (K : KernelSystem α) (hf : Active f)
    (e : Function.Bijective (L.targetSlot hf)) (d : Bool) :=
  (K.act y d).along _ (inverse_regular hf e O)

theorem realizesAction_reindexed (d : Bool) :
    RealizesAction (B.reindexed hf d) .lhs .rhs (reindexedAction K hf e d) := by
  constructor
  intro i j
  have w := (realizesComponent_reindexed (maps_label α P hf i) (maps_label α P hf j)
    ((B.actionRealization d y).hasFullImage _ _)).pullback (inverse hf e) (inverse_regular hf e O)
    (fun g => ⟨_, inverse_pull hf e g⟩)
  exact w.reindex (Z' := (P.matrixModule j).fst) (S' := (P.matrixModule i).snd)
    (Equiv.refl (P.idx j)) (.refl _)
    (fun g s t => congrArg (fun u => (P.matrixModule j).fst.m u s t) (pull_inverse hf e g))
    (fun g s t => congrArg (fun u => (P.matrixModule i).snd.m u s t) (pull_inverse hf e g))

include B ds e in
theorem map_quasiIso_iff (w : Bool) :
    CochainMap.QuasiIso (K.map hf w) ↔ ∀ i j,
      (s.map w hf (maps_label α P hf i) (maps_label α P hf j)).QuasiIso := by
  have eqv : (K.act x w).Intertwines (reindexedAction K hf e w) (chainMap (K.map hf w)) := by
    intro g v
    have q := K.act_map hf w (inverse hf e g) v
    rw [pull_inverse] at q
    exact q
  exact (B.actionRealization w x).quasiIso_iff (B.realizesAction_reindexed hf e w)
    (ds.reductive x) (ds.spansCoordinates x) (K.equivariantComplex x w)
    (fun g => K.equivariantComplex y w (inverse hf e g))
    eqv (f := FamilyRealization.reindexedMap s hf w)
    (fun i j => (B.map w hf (maps_label α P hf i) (maps_label α P hf j)).intertwines)

include B ds in
theorem depth_iff (x : J) (w : Bool) (n : ℤ) :
    Morita.VanishesBelow (K.obj x w) n ↔ ∀ i j, Morita.VanishesBelow (s.component w x i j) n :=
  (B.actionRealization w x).depth_iff (ds.reductive x) (ds.spansCoordinates x)
    (K.equivariantComplex x w) n

abbrev tensorAction (K : KernelSystem α) (c : Cuts p q) (l r : Bool) :
    RationalRep (doubles O (L.slotsAt x)) (K.obj a l ⊗ K.obj b r : Cochain) :=
  L.tensorAct c (K.act a l) (K.act b r)

theorem realizesAction_tensorEmbedding (l r : Bool) :
    RealizesAction (B.tensorEmbedding c l r) .lhs .rhs (tensorAction K c l r) :=
  ⟨fun i j => realizesComponent_tensor (splits_label α P c i) (splits_label α P c j)
    ((B.actionRealization l a).hasFullImage _ _) ((B.actionRealization r b).hasFullImage _ _)⟩

theorem equivariantComplex_tensorAction (K : KernelSystem α) (c : Cuts p q) (l r : Bool) :
    EquivariantComplex (K.obj a l ⊗ K.obj b r).cx (tensorAction K c l r) :=
  fun g => (K.equivariantComplex a l (L.part2 c.fst g)).tensor (K.equivariantComplex b r
      (L.part2 c.snd g))

theorem tensorAction_map (K : KernelSystem α) (c : Cuts p q) {d l r} (δ : ChargeSplit d l r) :
    (K.act x d).Intertwines (tensorAction K c l r) (chainMap (K.split c δ)) :=
  K.act_split c δ

theorem intertwines_tensorEmbedding {d l r} (δ : SplitsWeight d l r) (i j) :
    (B.matrixEmbedding d x i j).Intertwines (B.tensorEmbedding c l r i j)
      (FamilyRealization.splitMap s c δ i j) (K.split c (toChargeSplit δ)) :=
  (B.split δ c (splits_label α P c i) (splits_label α P c j)).intertwines

include B ds

theorem unmarkedSplit_quasiIso_iff :
    CochainMap.QuasiIso (K.split c .unmarked) ↔
      ∀ i j, (FamilyRealization.splitMap s c .nil i j).QuasiIso :=
  (B.actionRealization false x).quasiIso_iff (B.realizesAction_tensorEmbedding c false false)
    (ds.reductive x) (ds.spansCoordinates x) (K.equivariantComplex x false)
    (equivariantComplex_tensorAction K c false false) (tensorAction_map K c .unmarked)
    (B.intertwines_tensorEmbedding c .nil)

theorem markedSplit_quasiIso_iff :
    HomologyProduct (K.split c .left) (K.split c .right) ↔ ∀ i j,
      HomologyProduct (FamilyRealization.splitMap s c (.l true) i j)
        (FamilyRealization.splitMap s c (.r true) i j) :=
  (B.actionRealization true x).pair_quasiIso_iff (B.realizesAction_tensorEmbedding c true false)
    (B.realizesAction_tensorEmbedding c false true)
    (ds.reductive x) (ds.spansCoordinates x) (K.equivariantComplex x true)
    (equivariantComplex_tensorAction K c true false) (equivariantComplex_tensorAction K c false
        true)
    (tensorAction_map K c .left) (B.intertwines_tensorEmbedding c (.l true))
    (tensorAction_map K c .right) (B.intertwines_tensorEmbedding c (.r true))

theorem segal_iff : K.Segal ↔ SegalCondition s := by
  constructor
  · intro h
    constructor
    · intro _ _ _ _ _ c i j _ _ _ _ I J'
      obtain ⟨rfl, rfl⟩ := split_labels_eq I
      obtain ⟨rfl, rfl⟩ := split_labels_eq J'
      exact (B.unmarkedSplit_quasiIso_iff ds c).mp (h.unmarked_quasiIso c) i j
    · intro _ _ _ _ _ c i j _ _ _ _ I J'
      obtain ⟨rfl, rfl⟩ := split_labels_eq I
      obtain ⟨rfl, rfl⟩ := split_labels_eq J'
      exact (B.markedSplit_quasiIso_iff ds c).mp (h.marked c) i j
  · intro h
    constructor
    · intro _ _ _ _ _ c
      exact (B.unmarkedSplit_quasiIso_iff ds c).mpr fun i j =>
        h.onBase c (splits_label α P c i) (splits_label α P c j)
    · intro _ _ _ _ _ c
      exact (B.markedSplit_quasiIso_iff ds c).mpr fun i j =>
        h.ideal c (splits_label α P c i) (splits_label α P c j)

end MatrixKernel.SystemRealization

variable (K : KernelSystem α) (ds : MatrixKernel.CompleteLabels P)
include ds

theorem KernelSystem.depth_iff (x : J) (w : Bool) (n : ℤ) :
    Morita.VanishesBelow (K.obj x w) n ↔ ∀ i j, Morita.VanishesBelow
      ((K.matrixSystem P).component w x i j) n :=
  (K.matrixLaws P).depth_iff ds x w n

theorem KernelSystem.segal_iff :
    K.Segal ↔ SegalCondition (K.matrixSystem P).toExtensionData :=
  (K.matrixLaws P).segal_iff ds

theorem KernelSystem.quasiIso_iff_entries
    (hf : Active f) (e : Function.Bijective (L.targetSlot hf)) (w : Bool) :
    CochainMap.QuasiIso (K.map hf w) ↔ ∀ i j,
      ((K.matrixSystem P).map w hf (MatrixKernel.maps_label α P hf i) (MatrixKernel.maps_label α P hf j)).QuasiIso :=
  (K.matrixLaws P).map_quasiIso_iff ds hf e w

omit ds in
theorem KernelSystem.Hom.quasi_iff {K T : KernelSystem α}
    (h : K.Hom T) (ds : MatrixKernel.CompleteLabels P) (x : J) (w : Bool) :
    CochainMap.QuasiIso (h.app x w) ↔ ∀ i j, ((h.matrixSystem P).app w x i j).QuasiIso :=
  ((K.matrixLaws P).actionRealization w x).quasiIso_iff
    ((T.matrixLaws P).actionRealization w x).toRealizesAction
    (ds.reductive x) (ds.spansCoordinates x)
    (K.equivariantComplex x w) (T.equivariantComplex x w)
    (h.equi x w) (h.operates_matrixSystem P w x)

end

end OAI.RepresentationTheory.Graded
