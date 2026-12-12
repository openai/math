import OAI.RepresentationTheory.Graded.MatrixKernel

/-!
Balanced maps factor through contraction of the middle matrix index. Compatibility with the scalar
actions yields a realization by complexes.
-/

/-!
## Factoring tensor-coefficient matrices

For a reductive group, an equivariant matrix over U ⊗ V is a sum of composites of
equivariant matrices over U and V separately.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open OAI.Algebra.BigradedComplex Algebraic
open scoped Classical TensorProduct

namespace MatrixKernel

variable {G H : Type} [Group G] [Group H] {O : CoordinateRing G} {P : CoordinateRing H}
    {U V W : Type}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {I : Type} {X : I → MatrixModule O} {i j k : I}
    {M : I → I → Type} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module ℂ (M i j)]

section roll

variable {L N P' : Type} [Fintype P']

def tensorContract :
    Matrix N P' U →ₗ[ℂ] Matrix P' L V →ₗ[ℂ] Matrix N L (U ⊗[ℂ] V) :=
  Entry.pair (TensorProduct.mk ..)

theorem tensorContract_apply (A : Matrix N P' U) (B : Matrix P' L V) (s t) :
    tensorContract A B s t = ∑ q, A s q ⊗ₜ[ℂ] B q t := rfl

theorem map_tensorContract (f : (U ⊗[ℂ] V) →ₗ[ℂ] W) (A : Matrix N P' U) (B : Matrix P' L V) :
    Entry.map f (tensorContract A B) = Entry.pair (TensorProduct.curry f) A B := by
  ext s t
  simp [tensorContract_apply, Entry.pair_apply]

theorem lift_tensorContract (b : U →ₗ[ℂ] V →ₗ[ℂ] W) (A : Matrix N P' U) (B : Matrix P' L V) :
    Entry.map (TensorProduct.lift b) (tensorContract A B) = Entry.pair b A B := by
  ext s t
  simp [tensorContract_apply, Entry.pair_apply]

end roll

theorem equivariant_tensor (α : RationalRep O U) (β : RationalRep O V) :
    MatrixModule.EquiPair α β (α.tensor β) (TensorProduct.mk ..) :=
  fun g u v => TensorProduct.map_tmul (α g) (β g) u v

variable {S T Z : MatrixModule O} {α : RationalRep O U} {β : RationalRep O V}

/-- Composition of matrices with output tensor coefficients. -/
def tensorCompose :
    T.hom Z α →ₗ[ℂ] S.hom T β →ₗ[ℂ] S.hom Z (α.tensor β) :=
  S.comp T Z (equivariant_tensor α β)

theorem tensorCompose_val (A : T.hom Z α) (B : S.hom T β) :
    (tensorCompose A B).val = tensorContract A.val B.val := rfl

structure SpannedByComposites (X : I → MatrixModule O) (S Z : MatrixModule O) (α : RationalRep O U)
    (β : RationalRep O V) :
    Prop where
  induction (C : S.hom Z (α.tensor β)) {p : S.hom Z (α.tensor β) → Prop}
      (zero : p 0) (add : ∀ C D, p C → p D → p (C+D))
      (hinge : ∀ i (A : (X i).hom Z α) (B : S.hom (X i) β), p (tensorCompose A B)) : p C

attribute [elab_as_elim] SpannedByComposites.induction

def projectInvariants (r : Reductive O) (S Z : MatrixModule O) (α : RationalRep O U) :
    S.mats Z U →ₗ[ℂ] S.hom Z α :=
  (reynolds r S Z α).codRestrict _ (reynolds_mem r S Z α)

private theorem tensorCompose_span (r : Reductive O)
    {p : S.hom Z (α.tensor β) → Prop} (zero : p 0)
    (add : ∀ C D, p C → p D → p (C+D))
    (h : ∀ (A : Matrix Z.indices Unit U) (B : Matrix Unit S.indices V),
      p (projectInvariants r S Z (α.tensor β) (tensorContract A B))) :
    ∀ C, p C := by
  suffices hs : ∀ C, p (projectInvariants r S Z (α.tensor β) C) from fun C =>
    (show projectInvariants r S Z (α.tensor β) C.val = C from Subtype.ext (reynolds_eq r C.2)) ▸ hs C.val
  intro C
  induction C using matrix_induction with
  | zero => rwa [map_zero]
  | add C D ih ih' => rw [map_add]; exact add _ _ ih ih'
  | single z s t =>
    induction t using TensorProduct.inductionOn with
    | add t u ih ih' => rw [Matrix.single_add,map_add]; exact add _ _ ih ih'
    | tmul u v =>
      have e : Matrix.single z s (u ⊗ₜ[ℂ] v) =
          tensorContract (Matrix.single z () u) (Matrix.single () s v) := by
        ext z' s'
        by_cases hz : z = z' <;> by_cases hs : s = s' <;>
          simp [tensorContract_apply, hz, hs]
      rw [e]; exact h _ _

theorem SpansColumns.spannedByComposites (h : SpansColumns X Z α) (r : Reductive O)
    (S : MatrixModule O) (β : RationalRep O V) : SpannedByComposites X S Z α β where
  induction C p hz ha hb := by
    apply tensorCompose_span r hz ha _ C
    intro A B
    induction A using h.induction with
    | zero => simpa
    | add A D ih ih' => rw [map_add,LinearMap.add_apply,map_add]; exact ha _ _ ih ih'
    | atom i E f =>
      have e : projectInvariants r S Z (α.tensor β) (tensorContract (Entry.right f E.val) B) =
          tensorCompose E (projectInvariants r S (X i) β (Entry.left f B)) := Subtype.ext (by
        change reynolds r S Z _ (Entry.pair _ _ _) = _
        rw [Entry.pair_slide, reynolds_pair_right r (equivariant_tensor α β) E.2]
        rfl)
      rw [e]; exact hb i E _

theorem SpansRows.spannedByComposites (h : SpansRows X S β) (r : Reductive O)
    (Z : MatrixModule O) (α : RationalRep O U) : SpannedByComposites X S Z α β where
  induction C p hz ha hb := by
    apply tensorCompose_span r hz ha _ C
    intro A B
    induction B using h.induction with
    | zero => simpa
    | add B D ih ih' => rw [map_add,map_add]; exact ha _ _ ih ih'
    | atom i E f =>
      have e : projectInvariants r S Z (α.tensor β) (tensorContract A (Entry.left f E.val)) =
          tensorCompose (projectInvariants r (X i) Z α (Entry.right f A)) E := Subtype.ext (by
        change reynolds r S Z _ (Entry.pair _ _ _) = _
        rw [← Entry.pair_slide, reynolds_pair_left r (equivariant_tensor α β) _ E.2]
        rfl)
      rw [e]; exact hb i _ E

theorem SpansCoordinates.spannedByComposites (x : SpansCoordinates X) (r : Reductive O)
    (S Z : MatrixModule O)
    (α : RationalRep O U) (β : RationalRep O V) : SpannedByComposites X S Z α β :=
  (x.columns r Z α).spannedByComposites r S β

theorem exists_equivariant_projection (r : Reductive O) {A : Submodule ℂ U} (h : α.Stable A) :
    ∃ f : U →ₗ[ℂ] U, α.Intertwines α f ∧ (∀ u, f u ∈ A) ∧ ∀ u ∈ A, f u = u := by

  obtain ⟨q, hq, e⟩ := r.retraction (α.maps_sub A h) Subtype.val_injective
  exact ⟨_, (α.maps_sub A h).comp hq, fun u => (q u).2, fun u hu =>
    congrArg Subtype.val (LinearMap.congr_fun e ⟨u, hu⟩)⟩

end MatrixKernel

end

end OAI.RepresentationTheory.Graded

/-! Only scalar changes at the middle label are needed as relations on the composites. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open OAI.Algebra.BigradedComplex Algebraic
open scoped Classical TensorProduct

namespace MatrixKernel

variable {G H : Type} [Group G] [Group H] {O : CoordinateRing G} {P : CoordinateRing H}
    {U V W : Type}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {I : Type} {X : I → MatrixModule O} {i j k : I}
    {M : I → I → Type} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module ℂ (M i j)]

variable {S T Z Z' : MatrixModule O} {α : RationalRep O U} {β : RationalRep O V}

/-- Left and right scalar actions. -/
def composeLeft : T.scalar Z →ₗ[ℂ] S.hom T α →ₗ[ℂ] S.hom Z α :=
  restrictPair Entry.left (fun _ hf _ hA => left_mem hf hA)

def composeRight : S.scalar T →ₗ[ℂ] T.hom Z α →ₗ[ℂ] S.hom Z α :=
  restrictPair Entry.right (fun _ hf _ hA => right_mem hf hA)

theorem composeLeft_tensorCompose (f : Z.scalar Z') (A : T.hom Z α) (B : S.hom T β) :
    composeLeft f (tensorCompose A B) = tensorCompose (composeLeft f A) B :=
  Subtype.ext (Entry.left_pair _ f.val A.val B.val)

theorem composeRight_tensorCompose (f : Z'.scalar S) (A : T.hom Z α) (B : S.hom T β) :
    composeRight f (tensorCompose A B) = tensorCompose A (composeRight f B) :=
  Subtype.ext (Entry.right_pair _ f.val A.val B.val)

def Balanced (X : I → MatrixModule O)
    (g : ∀ i, (X i).hom Z α →ₗ[ℂ] S.hom (X i) β →ₗ[ℂ] W) : Prop :=
  ∀ i j (f : ScalarIntertwiner X i j) (A : (X j).hom Z α) (B : S.hom (X i) β),
    g i (composeRight f A) B = g j A (composeLeft f B)

namespace Balanced

private theorem exists_pseudoinverse (f : U →ₗ[ℂ] V) :
    ∃ p : V →ₗ[ℂ] U, ∀ u, f (p (f u)) = f u := by
  obtain ⟨q, e⟩ := f.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  obtain ⟨p, hp⟩ := q.exists_extend
  rw [← hp] at e
  exact ⟨p, fun u => congrArg Subtype.val (LinearMap.congr_fun e (f.rangeRestrict u))⟩

private theorem exists_dual_coefficients [Fintype I] (v : I → V) :
    ∃ f : I → Module.Dual ℂ V, ∀ i, ∑ j, f j (v i) • v j = v i := by
  let s : (I → ℂ) →ₗ[ℂ] V :=
    ∑ i, (LinearMap.proj i).smulRight (v i)
  obtain ⟨q, hq⟩ := exists_pseudoinverse s
  refine ⟨fun i => LinearMap.proj i ∘ₗ q, fun i => ?_⟩
  have hs : s (Pi.single i 1) = v i := by simp [s,Pi.single_apply]
  specialize hq (Pi.single i 1)
  rw [hs] at hq
  simpa [s] using hq

private theorem extend (v : I → V) (w : I → W)
    (h : ∀ (J : Type) [Fintype J] (f : J → I) (c : J → ℂ),
      ∑ j, c j • v (f j) = 0 → ∑ j, c j • w (f j) = 0) :
    ∃ l : V →ₗ[ℂ] W, ∀ i, l (v i) = w i := by
  let s := Finsupp.linearCombination ℂ v
  let t := Finsupp.linearCombination ℂ w
  have ker (c : I →₀ ℂ) : s c = 0 → t c = 0 := by
    simp only [s, t, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [← Finset.sum_attach c.support (fun i => c i • v i),
      ← Finset.sum_attach c.support (fun i => c i • w i)]
    exact h _ _ _
  obtain ⟨q, hq⟩ := exists_pseudoinverse s
  have he (c : I →₀ ℂ) : t (q (s c)) = t c := by
    rw [← sub_eq_zero, ← map_sub]
    exact ker _ (by rw [map_sub, hq, sub_self])
  exact ⟨t ∘ₗ q, fun i => by simpa [s, t] using he (Finsupp.single i 1)⟩

variable {J : Type} [Fintype J] (r : Reductive O)
    (s : J → I) (A : ∀ j, (X (s j)).hom Z α)
    (B : ∀ j, S.hom (X (s j)) β)

private theorem contract_sum (e : ∑ j, tensorCompose (A j) (B j) = 0)
    (t : S.indices) (d : Module.Dual ℂ V) :
    ∑ j, ∑ i, d ((B j).val i t) • (fun z => (A j).val z i) = 0 := by
  let l : (U ⊗[ℂ] V) →ₗ[ℂ] U :=
    TensorProduct.lift ((LinearMap.lsmul ℂ U) ∘ₗ d).flip
  ext z
  have q := congrArg (fun C => l (C.val z t)) e
  simpa [l, tensorCompose_val, Matrix.sum_apply, tensorContract_apply, Finset.sum_apply] using q

private theorem vanish (e : ∑ j, tensorCompose (A j) (B j) = 0)
    (t : S.indices) (f : Module.Dual ℂ (Z.indices → U)) :
    ∑ j, ∑ i, f (fun z => (A j).val z i) • (B j).val i t = 0 := by
  apply dual_ext
  intro d
  have q := congrArg f (contract_sum s A B e t d)
  simp only [map_sum, map_smul] at q ⊢
  simpa [mul_comm] using q

include r

private theorem exists_balancing_matrix (e : ∑ j, tensorCompose (A j) (B j) = 0) :
    ∃ F : ∀ i j, ScalarIntertwiner X (s i) (s j),
      (∀ i, ∑ j, composeRight (F i j) (A j) = A i) ∧
      (∀ j, ∑ i, composeLeft (F i j) (B i) = 0) := by
  let col : (Σ j, (X (s j)).indices) → Z.indices → U :=
    fun a z => (A a.1).val z a.2
  obtain ⟨p, hp⟩ := exists_dual_coefficients col
  let L (i j : J) : (X (s i)).mats (X (s j)) ℂ :=
    Matrix.of fun u t => p ⟨j, u⟩ (col ⟨i, t⟩)
  refine ⟨fun i j => scalarProjection r X _ _ (L i j), fun i => ?_, fun j => ?_⟩
  · have he : ∑ j, Entry.right (L i j) (A j).val = (A i).val := by
      ext z t
      simpa [col, L, Matrix.sum_apply, Entry.right_apply, Fintype.sum_sigma, Finset.sum_apply]
        using congrFun (hp ⟨i, t⟩) z
    replace he := congrArg (reynolds r (X (s i)) Z α) he
    rw [map_sum, reynolds_eq r (A i).2] at he
    simp_rw [fun j => reynolds_right r (L i j) (A j).2] at he
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact he

  · have he : ∑ i, Entry.left (L i j) (B i).val = 0 := by
      ext u t
      rw [Matrix.sum_apply]
      exact vanish s A B e t (p ⟨j, u⟩)
    replace he := congrArg (reynolds r S (X (s j)) β) he
    rw [map_sum, map_zero] at he
    simp_rw [fun i => reynolds_left r (L i j) (B i).2] at he
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact he

variable {g : ∀ i, (X i).hom Z α →ₗ[ℂ] S.hom (X i) β →ₗ[ℂ] W}

theorem vanishes_on_relations (h : Balanced X g) (e : ∑ j, tensorCompose (A j) (B j) = 0) :
    ∑ j, g (s j) (A j) (B j) = 0 := by
  obtain ⟨F, hF, hF'⟩ := exists_balancing_matrix r s A B e
  calc
    _ = ∑ i, ∑ j, g (s j) (A j) (composeLeft (F i j) (B i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [← h _ _, ← LinearMap.sum_apply, ← map_sum, hF]
    _ = 0 := ?_
  rw [Finset.sum_comm]
  simp only [← map_sum, hF', map_zero, Finset.sum_const_zero]

theorem lifts (h : Balanced X g) :
    ∃ f : S.hom Z (α.tensor β) →ₗ[ℂ] W,
      ∀ i (A : (X i).hom Z α) (B : S.hom (X i) β),
        f (tensorCompose A B) = g i A B := by
  let D := Σ i : I, (X i).hom Z α × S.hom (X i) β
  let v := fun d : D => tensorCompose d.2.1 d.2.2
  let w := fun d : D => g d.1 d.2.1 d.2.2
  obtain ⟨f, hf⟩ := extend v w (by
    intro J inst d c e
    have E := vanishes_on_relations r (fun j => (d j).1) (fun j => (d j).2.1)
      (fun j => c j • (d j).2.2) h (by simpa using e)
    simpa [w] using E)
  exact ⟨f, fun i A B => hf ⟨i, A, B⟩⟩

end Balanced
end MatrixKernel

end

end OAI.RepresentationTheory.Graded

/-!
## Extending a matrix test

Matrices composable along either side of the labels.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open OAI.Algebra.BigradedComplex Algebraic
open scoped Classical TensorProduct

namespace MatrixKernel

variable {G H : Type} [Group G] [Group H] {O : CoordinateRing G} {P : CoordinateRing H}
    {U V W : Type}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {I : Type} {X : I → MatrixModule O} {i j k : I}
    {M : I → I → Type} [∀ i j, AddCommGroup (M i j)] [∀ i j, Module ℂ (M i j)]

inductive Side
 | lhs | rhs

def Side.projection : Side → (G × G →* G)
 | .lhs => MonoidHom.fst ..
 | .rhs => MonoidHom.snd ..

theorem Side.regular (p : Side) : IsRegular (O.prod O) O p.projection := by
  cases p
  · exact .fst
  · exact .snd

theorem Side.surjective (p : Side) : Function.Surjective (p.projection (G := G)) :=
  fun g => ⟨(g, g), by cases p <;> rfl⟩

abbrev pullbackSide (X : I → MatrixModule O) (p : Side) (i : I) : MatrixModule (O.prod O) :=
  (X i).restrictAlong p.projection p.regular

abbrev pullbackAction (κ : RationalRep O U) (p : Side) : RationalRep (O.prod O) U :=
  κ.along p.projection p.regular

abbrev sideMatrices (X : I → MatrixModule O) (p q : Side) (α : RationalRep (O.prod O) U) (i j : I) :
    Submodule ℂ ((X i).mats (X j) U) :=
  (pullbackSide X q i).hom (pullbackSide X p j) α

attribute [local irreducible] MatrixModule.hom

abbrev FactorsThrough (X : I → MatrixModule O) (p d q : Side)
    (α : RationalRep (O.prod O) U) (β : RationalRep (O.prod O) V) : Prop :=
  ∀ i k, SpannedByComposites (pullbackSide X d) (pullbackSide X q i) (pullbackSide X p k) α β

theorem factorsThrough_left (r : Reductive O) (x : SpansCoordinates X)
    (p q : Side) (κ : RationalRep O U) (β : RationalRep (O.prod O) V) :
    FactorsThrough X p p q (pullbackAction κ p) β :=
  fun _ k =>
    ((x.columns r (X k) κ).pullback p.projection p.regular).spannedByComposites (r.prod r) _ β

theorem factorsThrough_right (r : Reductive O) (x : SpansCoordinates X)
    (p q : Side) (α : RationalRep (O.prod O) U) (κ : RationalRep O V) :
    FactorsThrough X p q q α (pullbackAction κ q) :=
  fun i _ =>
    ((x.rows r (X i) κ).pullback q.projection q.regular).spannedByComposites (r.prod r) _ α

abbrev MatrixFamily (X : I → MatrixModule O) (U : Type) :=
  ∀ i k, Set ((X i).mats (X k) U)

/-- Strings of sample tests with tensor coefficients. -/
def tensorComposites (s : MatrixFamily X U) (t : MatrixFamily X V) :
    MatrixFamily X (U ⊗[ℂ] V) :=
  fun i k => {C | ∃ j, ∃ A ∈ s j k, ∃ B ∈ t i j, tensorContract A B = C}

def EntriesGenerate (s : MatrixFamily X U) : Prop :=
  ∀ v {p : U → Prop}, p 0 → (∀ a b, p a → p b → p (a + b)) →
    (∀ i k, ∀ A ∈ s i k, ∀ x y, p (A x y)) → p v

structure SpansMatrices (s : MatrixFamily X U) (p q : Side) (α : RationalRep (O.prod O) U) :
    Prop where
  induction (i k : I) (A : (X i).mats (X k) U)
      (mem : A ∈ sideMatrices X p q α i k)
      {t : (X i).mats (X k) U → Prop} (zero : t 0)
      (add : ∀ A B, t A → t B → t (A + B)) (sample : ∀ A ∈ s i k, t A) :
    t A

variable {p d q : Side} {s : MatrixFamily X U} {t : MatrixFamily X V}
    {α : RationalRep (O.prod O) U} {β : RationalRep (O.prod O) V}

theorem SpansMatrices.of_all {s : MatrixFamily X U}
    (h : ∀ i k, ∀ A ∈ sideMatrices X p q α i k, A ∈ s i k) :
    SpansMatrices s p q α where
  induction i k A mem _ _ _ sample := sample A (h i k A mem)

theorem SpansMatrices.tensor (a : SpansMatrices s p d α) (b : SpansMatrices t d q β)
    (h : FactorsThrough X p d q α β) :
    SpansMatrices (tensorComposites s t) p q (α.tensor β) where
  induction i k C mem z zero add sample := by
    apply (h i k).induction (p := fun C => z C.val) ⟨C, mem⟩ zero
      (fun _ _ => add _ _)
    intro j A B
    rw [tensorCompose_val]
    refine a.induction j k A.val A.2 (t := fun A => z (tensorContract A B.val))
      (by simpa) (fun _ _ ha hb => by rw [map_add, LinearMap.add_apply]; exact add _ _ ha hb) ?_
    intro A ha
    exact b.induction i j B.val B.2 (by simpa)
      (fun _ _ ha hb => by rw [map_add]; exact add _ _ ha hb)
      (fun B hb => sample _ ⟨j, A, ha, B, hb, rfl⟩)

theorem SpansMatrices.entriesGenerate (a : SpansMatrices s .lhs .rhs α)
    (r : Reductive O) (x : SpansCoordinates X) : EntriesGenerate s := by
  intro v p zero add sample
  induction v using x.pair_induction r α with
  | zero => exact zero
  | add v w h k => exact add v w h k
  | entry i j A s t =>
    exact a.induction i j A.val A.2 (t := fun A => p (A s t)) zero
      (fun _ _ => add _ _) (fun _ h => sample i j _ h s t)

theorem EntriesGenerate.ext (hs : EntriesGenerate s) {f g : U →ₗ[ℂ] V}
    (h : ∀ i j, ∀ A ∈ s i j, Entry.map f A = Entry.map g A) : f = g :=
  LinearMap.ext fun u => hs u (p := fun u => f u = g u) (by simp)
    (fun _ _ h k => by rw [map_add, map_add, h, k])
    (fun i j A ha s t => congrArg (fun M => M s t) (h i j A ha))

theorem EntriesGenerate.pair (hs : EntriesGenerate (tensorComposites s t))
    {b c : U →ₗ[ℂ] V →ₗ[ℂ] W}
    (h : ∀ i j k, ∀ A ∈ s j k, ∀ B ∈ t i j,
      Entry.pair b A B = Entry.pair c A B) : b = c := by
  suffices TensorProduct.lift b = TensorProduct.lift c by
    ext u v
    simpa using LinearMap.congr_fun this (u ⊗ₜ[ℂ] v)
  apply hs.ext
  rintro i k C ⟨j, A, ha, B, hb, rfl⟩
  rw [lift_tensorContract, lift_tensorContract]
  exact h i j k A ha B hb

private theorem reassociate {w : MatrixFamily X W}
    (h : EntriesGenerate (tensorComposites s (tensorComposites t w))) :
    EntriesGenerate (tensorComposites (tensorComposites s t) w) := by
  intro v p zero add sample
  let e := (TensorProduct.assoc ℂ U V W).symm
  obtain ⟨v, rfl⟩ := e.surjective v
  apply h v (p := fun v => p (e v)) (by simpa)
    (fun _ _ h k => by rw [map_add]; exact add _ _ h k)
  rintro i l D ⟨k, A, ha, _, ⟨j, B, hb, C, hc, rfl⟩, rfl⟩ a b
  convert sample i l _ ⟨j, _, ⟨k, A, ha, B, hb, rfl⟩, C, hc, rfl⟩ a b using 1
  simp only [tensorContract_apply, TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
  rw [Finset.sum_comm]
  simp [e]

variable {X₁ X₂ Z : Type}
    [AddCommGroup X₁] [Module ℂ X₁] [AddCommGroup X₂] [Module ℂ X₂]
    [AddCommGroup Z] [Module ℂ Z]
    {f : U →ₗ[ℂ] V →ₗ[ℂ] X₁} {g : V →ₗ[ℂ] W →ₗ[ℂ] X₂}
    {r : X₁ →ₗ[ℂ] W →ₗ[ℂ] Z} {l : U →ₗ[ℂ] X₂ →ₗ[ℂ] Z}

theorem pair_assoc (h : ∀ a b c, l a (g b c) = r (f a b) c)
    {L M N P : Type} [Fintype M] [Fintype N]
    (A : Matrix L M U) (B : Matrix M N V) (C : Matrix N P W) :
    Entry.pair l A (Entry.pair g B C) = Entry.pair r (Entry.pair f A B) C := by
  ext
  simp only [Entry.pair_apply, map_sum, LinearMap.sum_apply, h]
  rw [Finset.sum_comm]

theorem assoc_of_entries {w : MatrixFamily X W}
    (hs : EntriesGenerate (tensorComposites (tensorComposites s t) w) ∨ EntriesGenerate
        (tensorComposites s (tensorComposites t w)))
    (h : ∀ i j k n, ∀ A ∈ s k n, ∀ B ∈ t j k, ∀ C ∈ w i j,
      Entry.pair l A (Entry.pair g B C) = Entry.pair r (Entry.pair f A B) C) :
    ∀ a b c, l a (g b c) = r (f a b) c := by
  suffices (TensorProduct.lift l ∘ₗ
        TensorProduct.map LinearMap.id (TensorProduct.lift g) ∘ₗ
        (TensorProduct.assoc ℂ U V W).toLinearMap) =
      TensorProduct.lift r ∘ₗ TensorProduct.map (TensorProduct.lift f) LinearMap.id by
    intro a b c
    simpa using LinearMap.congr_fun this ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c)
  apply (hs.elim id reassociate).ext
  rintro i n D ⟨j, _, ⟨k, A, ha, B, hb, rfl⟩, C, hc, rfl⟩
  ext a b
  replace h := congrArg (fun M => M a b) (h i j k n A ha B hb C hc)
  simp [tensorContract_apply, Entry.pair_apply, TensorProduct.sum_tmul] at h ⊢

  rw [Finset.sum_comm]
  exact h

end MatrixKernel

end

end OAI.RepresentationTheory.Graded
