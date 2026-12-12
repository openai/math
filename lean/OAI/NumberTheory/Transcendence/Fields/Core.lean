module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! # Field rank calculus

Shared wrappers around `IntermediateField`, algebraic independence and transcendence
degree, convenient to work in a fixed ambient field. No characteristic hypotheses needed.
-/

@[expose] public section
noncomputable section

universe u v w

open Set Function Cardinal

namespace IntermediateField

variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
  {K L M N : IntermediateField F E} {x : E} {s t : Set E}
  {E' : Type*} [Field E'] [Algebra F E']

/-! ## Adjoining to an intermediate field -/

/-- Adjoin a set to an intermediate field. -/
def adjoinSet (K : IntermediateField F E) (s : Set E) : IntermediateField F E :=
  (adjoin K s).restrictScalars F

section

variable (K s)

theorem adjoinSet_eq : K.adjoinSet s = K ⊔ adjoin F s := by
  rw [adjoinSet, restrictScalars_adjoin, adjoin_union, adjoin_self]

theorem le_adjoinSet : K ≤ K.adjoinSet s := by rw [adjoinSet_eq]; exact le_sup_left

theorem subset_adjoinSet : s ⊆ K.adjoinSet s := subset_adjoin K s

@[simp] theorem adjoinSet_empty : K.adjoinSet ∅ = K := by simp [adjoinSet_eq]

@[simp] theorem adjoinSet_bot : (⊥ : IntermediateField F E).adjoinSet s = adjoin F s := by
  simp [adjoinSet_eq]

@[simp] theorem adjoinSet_coe (L : IntermediateField F E) :
    K.adjoinSet (L : Set E) = K ⊔ L := by simp [adjoinSet_eq]

theorem map_adjoinSet (f : E →ₐ[F] E') :
    (K.adjoinSet s).map f = (K.map f).adjoinSet (f '' s) := by
  rw [adjoinSet_eq, adjoinSet_eq, map_sup, adjoin_map]

end

theorem adjoinSet_le_iff : K.adjoinSet s ≤ L ↔ K ≤ L ∧ s ⊆ L := by
  rw [adjoinSet_eq, sup_le_iff, adjoin_le_iff]

theorem adjoinSet_mono (h : K ≤ L) (hst : s ⊆ t) : K.adjoinSet s ≤ L.adjoinSet t :=
  adjoinSet_le_iff.mpr ⟨h.trans (le_adjoinSet ..), hst.trans (subset_adjoinSet ..)⟩

theorem adjoinSet_union (K : IntermediateField F E) (s t : Set E) :
    K.adjoinSet (s ∪ t) = (K.adjoinSet s).adjoinSet t := by
  simp only [adjoinSet_eq, adjoin_union, sup_assoc]

/-! ## Change of base -/

section

variable {I J : Type*} {a : I → E} {b : J → E}

variable {F' B : Type*} [Field F'] [Field B] [Algebra F' B] (g : E →+* B) (e : F ≃+* F')

theorem ai_of_ringHom (f : F →+* F')
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (f x))
    (h : AlgebraicIndependent F' (g ∘ a)) : AlgebraicIndependent F a := by
  let := f.toAlgebra
  let := ((algebraMap F' B).comp f).toAlgebra
  have : IsScalarTower F F' B := .of_algebraMap_eq fun _ => rfl
  let j : E →ₐ[F] B := { g with commutes' := he }
  exact (h.restrictScalars (algebraMap F F').injective).of_comp j

theorem ai_ringHom_iff
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (e x)) :
    AlgebraicIndependent F' (g ∘ a) ↔ AlgebraicIndependent F a := by
  refine ⟨ai_of_ringHom g e.toRingHom he, fun h => ?_⟩
  let := (g.comp (algebraMap F E)).toAlgebra
  let j : E →ₐ[F] B := { g with commutes' := fun _ => rfl }
  apply ai_of_ringHom (RingHom.id B) e.symm.toRingHom _ (h.map' j.injective)
  intro x
  change algebraMap F' B x = g (algebraMap F E (e.symm x))
  rw [he, RingEquiv.apply_symm_apply]

theorem isAlgebraic_ringHom_iff
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (e x)) :
    IsAlgebraic F' (g x) ↔ IsAlgebraic F x := by
  have h := ai_ringHom_iff (a := fun _ : Unit => x) g e he
  rw [algebraicIndependent_singleton_iff (), algebraicIndependent_singleton_iff ()] at h
  exact not_iff_not.mp h

theorem ai_bot : AlgebraicIndependent (⊥ : IntermediateField F E) a ↔
    AlgebraicIndependent F a :=
  ai_ringHom_iff (RingHom.id E) (botEquiv F E).symm.toRingEquiv (fun _ => rfl)

theorem ai_map_iff (f : E →ₐ[F] E') :
    AlgebraicIndependent (K.map f) (f ∘ a) ↔ AlgebraicIndependent K a :=
  ai_ringHom_iff f.toRingHom (K.equivMap f).toRingEquiv (fun _ => rfl)

theorem _root_.AlgebraicIndependent.mono_base (h : AlgebraicIndependent L a) (hKL : K ≤ L) :
    AlgebraicIndependent K a :=
  ai_of_ringHom (RingHom.id E) (inclusion hKL).toRingHom (fun _ => rfl) h

theorem ai_sum_comm : AlgebraicIndependent F (Sum.elim a b) ↔
    AlgebraicIndependent F (Sum.elim b a) :=
  algebraicIndependent_equiv' (Equiv.sumComm ..) (by ext (_ | _) <;> rfl)

theorem ai_sum_iff : AlgebraicIndependent F (Sum.elim a b) ↔
    AlgebraicIndependent F a ∧ AlgebraicIndependent (adjoin F (range a)) b := by
  rw [ai_sum_comm, AlgebraicIndependent.sumElim_iff, algebraicIndependent_adjoin_iff]

theorem ai_sum_iff' : AlgebraicIndependent K (Sum.elim a b) ↔
    AlgebraicIndependent K a ∧ AlgebraicIndependent (K.adjoinSet (range a)) b :=
  ai_sum_iff

end

/-! ## Algebraic closure -/

/-- Relative algebraic closure in the ambient field. -/
def acl (K : IntermediateField F E) : IntermediateField F E :=
  (algebraicClosure K E).restrictScalars F

theorem mem_acl : x ∈ K.acl ↔ IsAlgebraic K x :=
  mem_algebraicClosure_iff

theorem le_acl (K : IntermediateField F E) : K ≤ K.acl :=
  fun x hx => (algebraicClosure K E).algebraMap_mem ⟨x, hx⟩

theorem acl_mono (h : K ≤ L) : K.acl ≤ L.acl :=
  algebraicClosure.le_restrictScalars K (extendScalars h) E

theorem _root_.IsAlgebraic.mono_base (hx : IsAlgebraic K x) (h : K ≤ L) : IsAlgebraic L x :=
  mem_acl.mp (acl_mono h (mem_acl.mpr hx))

theorem ai_acl_iff {ι : Type*} {a : ι → E} :
    AlgebraicIndependent K.acl a ↔ AlgebraicIndependent K a :=
  ⟨fun h => h.mono_base K.le_acl, fun h => h.algebraicClosure⟩

@[simp] theorem acl_acl (K : IntermediateField F E) : K.acl.acl = K.acl := by
  ext x
  rw [mem_acl, mem_acl]
  exact not_iff_not.mp (algebraicIndependent_iff_transcendental.symm.trans <|
    ai_acl_iff.trans algebraicIndependent_iff_transcendental)

theorem acl_le_acl : K.acl ≤ L.acl ↔ K ≤ L.acl :=
  ⟨le_trans K.le_acl, fun h => L.acl_acl ▸ acl_mono h⟩

theorem map_mem_acl (f : E →ₐ[F] E') :
    f x ∈ (K.map f).acl ↔ x ∈ K.acl :=
  mem_acl.trans ((isAlgebraic_ringHom_iff f.toRingHom (K.equivMap f).toRingEquiv
    (fun _ => rfl)).trans mem_acl.symm)

theorem map_acl_le (f : E →ₐ[F] E') (K : IntermediateField F E) :
    K.acl.map f ≤ (K.map f).acl :=
  map_le_iff_le_comap.mpr fun _ h => (map_mem_acl f).mpr h

theorem acl_eq_self (K : IntermediateField F E) [IsAlgClosed K] : K.acl = K := by
  refine le_antisymm ?_ K.le_acl
  rw [acl, eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K E)]
  rintro _ ⟨x, rfl⟩
  exact x.2

theorem isAlgebraic_iff_mem [IsAlgClosed K] : IsAlgebraic K x ↔ x ∈ K := by
  rw [← mem_acl, acl_eq_self]

instance (K : IntermediateField F E) [IsAlgClosed E] : IsAlgClosed K.acl :=
  show IsAlgClosed (algebraicClosure K E) from IsAlgClosure.isAlgClosed K

/-- Like `IsAlgClosed.of_ringEquiv`, without universe constraint. -/
theorem isAlgClosed_transfer {A B : Type*} [Field A] [Field B] [IsAlgClosed A] (e : A ≃+* B) :
    IsAlgClosed B := by
  constructor
  intro p
  have := (IsAlgClosed.splits (p.map e.symm.toRingHom)).map e.toRingHom
  simpa [Polynomial.map_map] using this

theorem isAlgClosed_map (f : E →ₐ[F] E') (K : IntermediateField F E) [IsAlgClosed K] :
    IsAlgClosed (K.map f) :=
  isAlgClosed_transfer (K.equivMap f).toRingEquiv

theorem map_acl (f : E →ₐ[F] E') (K : IntermediateField F E) [IsAlgClosed E] :
    K.acl.map f = (K.map f).acl := by
  have := isAlgClosed_map f K.acl
  exact le_antisymm (map_acl_le f K)
    ((acl_mono (map_mono f K.le_acl)).trans_eq (acl_eq_self _))

theorem acl_bot : (⊥ : IntermediateField F E).acl = algebraicClosure F E := by
  ext x
  rw [mem_acl, mem_algebraicClosure_iff]
  exact isAlgebraic_ringHom_iff (RingHom.id E) (botEquiv F E).symm.toRingEquiv (fun _ => rfl)

/-! ## Finitary character -/

section
variable {ι : Type*} [Nonempty ι] {A : ι → IntermediateField F E} (hA : Directed (· ≤ ·) A)
include hA

theorem mem_directed_iSup : x ∈ iSup A ↔ ∃ i, x ∈ A i := by
  rw [← SetLike.mem_coe, coe_iSup_of_directed hA, mem_iUnion]
  rfl

theorem exists_of_finite_mem {J : Type*} [Finite J] (a : J → E) (h : ∀ j, a j ∈ iSup A) :
    ∃ i, ∀ j, a j ∈ A i := by
  choose f hf using fun j => (mem_directed_iSup hA).mp (h j)
  obtain ⟨i, hi⟩ := hA.finite_le f
  exact ⟨i, fun j => hi j (hf j)⟩

theorem ai_iSup {J : Type*} {a : J → E} :
    AlgebraicIndependent ↥(iSup A) a ↔ ∀ i, AlgebraicIndependent (A i) a := by
  refine ⟨fun h i => h.mono_base (le_iSup ..), fun h => algebraicIndependent_iff.mpr ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := exists_of_finite_mem hA (fun x : p.coeffs => x.1.1) (fun x => x.1.2)
  let f := (inclusion (le_iSup A i)).toRingHom
  have hm : p ∈ range (MvPolynomial.map f) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun x hx => ⟨⟨x, hi ⟨x, hx⟩⟩, rfl⟩
  obtain ⟨q, rfl⟩ := hm
  rw [(h i).eq_zero_of_aeval_eq_zero q
    ((MvPolynomial.eval₂_map f a (algebraMap _ E) q).symm.trans hp), map_zero]

theorem mem_acl_iSup : x ∈ (iSup A).acl ↔ ∃ i, x ∈ (A i).acl := by
  rw [← not_iff_not, not_exists]
  simp only [mem_acl, ← Transcendental.eq_def, ← algebraicIndependent_iff_transcendental,
    ai_iSup hA]

end

section

variable {ι : Type*} {a : ι → E}

theorem adjoinSet_finite (K : IntermediateField F E) (a : ι → E) :
    K.adjoinSet (range a) = ⨆ t : Finset ι, K.adjoinSet (a '' t) := by
  let f := fun t : Finset ι => K.adjoinSet (a '' t)
  refine le_antisymm (adjoinSet_le_iff.mpr
    ⟨(le_adjoinSet ..).trans (le_iSup f ∅), ?_⟩)
    (iSup_le fun t => adjoinSet_mono le_rfl (image_subset_range ..))
  rintro _ ⟨i, rfl⟩
  exact le_iSup f {i} (subset_adjoinSet _ _ ⟨i, Finset.mem_singleton_self _, rfl⟩)

theorem mem_acl_adjoinSet_range : x ∈ (K.adjoinSet (range a)).acl ↔
    ∃ t : Finset ι, x ∈ (K.adjoinSet (a '' t)).acl := by
  rw [adjoinSet_finite]
  exact mem_acl_iSup (Monotone.directed_le fun _ _ h =>
    adjoinSet_mono le_rfl (image_mono h))

end
/-! ## Relative transcendence degree -/

open AlgebraicIndependent

/-- Relative transcendence degree: `trdeg (K ∨ L) / K`. -/
def relDegree (K L : IntermediateField F E) : Cardinal.{u} :=
  Algebra.trdeg K (adjoin K (L : Set E))

variable {I : Type u} {a : I → E}

theorem matroid_indep : (matroid F E).Indep s ↔ AlgebraicIndependent F ((↑) : s → E) :=
  matroid_indep_iff

theorem matroid_closure : (matroid F E).closure s = ((adjoin F s).acl : Set E) := by
  ext
  rw [matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure,
    SetLike.mem_coe, mem_acl, isAlgebraic_adjoin_iff]

theorem matroid_closure' :
    (matroid K E).closure s = ((K.adjoinSet s).acl : Set E) :=
  matroid_closure

theorem mk_le_cRk (h : AlgebraicIndependent F a) (hs : ∀ i, a i ∈ s) :
    #I ≤ (matroid F E).cRk s := by
  rw [mk_congr (Equiv.ofInjective a h.injective)]
  exact (matroid_indep.mpr h.coe_range).cardinalMk_le_cRk_of_subset
    (range_subset_iff.mpr hs)

theorem trdeg_eq_cRk (K : IntermediateField F E) :
    Algebra.trdeg F K = (matroid F E).cRk K := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
    rw [← hs.cardinalMk_eq_trdeg]
    exact mk_le_cRk (hs.1.map' K.val.injective) fun i => i.1.2
  · apply Matroid.cRk_le_iff.mpr
    intro s hs
    let a : s → K := fun x => ⟨x, hs.subset x.2⟩
    exact (of_comp (x := a) K.val (matroid_indep.mp hs.indep)).cardinalMk_le_trdeg

theorem trdeg_adjoin_eq_cRk (F : Type*) [Field F] [Algebra F E] (s : Set E) :
    Algebra.trdeg F (adjoin F s) = (matroid F E).cRk s := by
  rw [trdeg_eq_cRk]
  refine le_antisymm ?_ ((matroid F E).cRk_mono (subset_adjoin F s))
  rw [← Matroid.cRk_closure _ s, matroid_closure]
  exact (matroid F E).cRk_mono (le_acl _)

theorem relDegree_eq_cRk (K L : IntermediateField F E) :
    K.relDegree L = (matroid K E).cRk L := by
  rw [relDegree, trdeg_adjoin_eq_cRk]

theorem relDegree_le (h : L ≤ (K ⊔ M).acl) : K.relDegree L ≤ K.relDegree M := by
  rw [relDegree_eq_cRk, relDegree_eq_cRk, ← Matroid.cRk_closure _ (M : Set E),
    matroid_closure', adjoinSet_coe]
  exact (matroid K E).cRk_mono h

theorem relDegree_mono (h : L ≤ M) : K.relDegree L ≤ K.relDegree M :=
  relDegree_le (h.trans (le_sup_right.trans (le_acl _)))

@[simp] theorem relDegree_sup (K L : IntermediateField F E) :
    K.relDegree (K ⊔ L) = K.relDegree L :=
  le_antisymm (relDegree_le (le_acl _)) (relDegree_mono le_sup_right)

@[simp] theorem relDegree_acl (K L : IntermediateField F E) :
    K.relDegree L.acl = K.relDegree L :=
  le_antisymm (relDegree_le (acl_mono le_sup_right)) (relDegree_mono L.le_acl)

theorem relDegree_adjoinSet (K : IntermediateField F E) (s : Set E) :
    K.relDegree (K.adjoinSet s) = Algebra.trdeg K (adjoin K s) := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk]; rfl

theorem relDegree_top (K : IntermediateField F E) :
    K.relDegree ⊤ = Algebra.trdeg K E := by
  rw [relDegree_eq_cRk, ← matroid_cRank_eq, ← Matroid.cRk_ground,
    matroid_e, coe_top]

theorem relDegree_anti (h : K ≤ L.acl) : L.relDegree M ≤ K.relDegree M := by
  rw [relDegree_eq_cRk, relDegree_eq_cRk]
  exact Matroid.cRk_le_iff.mpr fun _ hs =>
    mk_le_cRk ((ai_acl_iff.mpr (matroid_indep.mp hs.indep)).mono_base h)
      (fun i => hs.subset i.2)

@[simp] theorem acl_relDegree (K L : IntermediateField F E) :
    K.acl.relDegree L = K.relDegree L :=
  le_antisymm (relDegree_anti (K.le_acl.trans (le_acl _))) (relDegree_anti le_rfl)

theorem relDegree_eq_zero : K.relDegree L = 0 ↔ L ≤ K.acl := by
  rw [relDegree, trdeg_eq_zero_iff, isAlgebraic_adjoin_iff_isAlgebraic]
  simp only [← mem_acl]
  exact forall₂_congr fun _ _ => .rfl

@[simp] theorem relDegree_self (K : IntermediateField F E) : K.relDegree K = 0 :=
  relDegree_eq_zero.mpr K.le_acl

theorem bot_relDegree (L : IntermediateField F E) :
    relDegree ⊥ L = Algebra.trdeg F L := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk]
  exact le_antisymm
    (Matroid.cRk_le_iff.mpr fun _ hs =>
      mk_le_cRk (ai_bot.mp (matroid_indep.mp hs.indep)) (fun i => hs.subset i.2))
    (Matroid.cRk_le_iff.mpr fun _ hs =>
      mk_le_cRk (ai_bot.mpr (matroid_indep.mp hs.indep)) (fun i => hs.subset i.2))

theorem relDegree_of_le (h : K ≤ L) :
    K.relDegree L = Algebra.trdeg K (extendScalars h) := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk, coe_extendScalars]

private theorem tower_aux (h : K ≤ L) :
    Algebra.trdeg F K + K.relDegree L = Algebra.trdeg F L := by
  rw [relDegree_of_le h, trdeg_add_eq]
  rfl

theorem relDegree_tower (h : K ≤ L) (h' : L ≤ M) :
    K.relDegree L + L.relDegree M = K.relDegree M := by
  rw [relDegree_of_le h, relDegree_of_le (h.trans h')]
  have hr : (extendScalars h).relDegree (extendScalars (h.trans h')) = L.relDegree M := by
    rw [relDegree_eq_cRk, relDegree_eq_cRk, coe_extendScalars]
    rfl
  rw [← hr]
  exact tower_aux (show extendScalars h ≤ extendScalars (h.trans h') from h')

theorem relDegree_add (K L M : IntermediateField F E) :
    K.relDegree L + (K ⊔ L).relDegree M = K.relDegree (L ⊔ M) := by
  have := relDegree_tower (show K ≤ K ⊔ L from le_sup_left)
    (show K ⊔ L ≤ K ⊔ L ⊔ M from le_sup_left)
  rwa [relDegree_sup, relDegree_sup, sup_assoc, relDegree_sup] at this

theorem relDegree_triangle (K L M : IntermediateField F E) :
    K.relDegree (L ⊔ M) ≤ K.relDegree L + L.relDegree M := by
  rw [← relDegree_add]
  exact add_le_add le_rfl (relDegree_anti (le_sup_right.trans (le_acl _)))

theorem relDegree_sup_le (K L M : IntermediateField F E) :
    K.relDegree (L ⊔ M) ≤ K.relDegree L + K.relDegree M := by
  rw [← relDegree_add]
  exact add_le_add le_rfl (relDegree_anti (le_sup_left.trans (le_acl _)))

theorem le_acl_of_relDegree_le (h : K.relDegree (L ⊔ M) ≤ K.relDegree L)
    (fin : K.relDegree L < ℵ₀) : M ≤ (K ⊔ L).acl := by
  rw [← relDegree_add] at h
  rw [← relDegree_eq_zero]
  refine nonpos_iff_eq_zero.mp ((add_le_add_iff_of_lt_aleph0 fin).mp ?_)
  rwa [zero_add, add_comm]

/-! ## Independence criteria and bases -/

theorem exists_ai_of_le_cRk (h : #I ≤ (matroid F E).cRk s) :
    ∃ a : I → E, AlgebraicIndependent F a ∧ ∀ i, a i ∈ s := by
  obtain ⟨t, ht⟩ := (matroid F E).exists_isBasis s
  rw [← ht.cardinalMk_eq_cRk] at h
  obtain ⟨f⟩ := h
  exact ⟨_, (matroid_indep.mp ht.indep).comp f f.injective, fun i => ht.subset (f i).2⟩

theorem trdeg_adjoin_le (F : Type*) [Field F] [Algebra F E] (a : I → E) :
    Algebra.trdeg F (adjoin F (range a)) ≤ #I := by
  rw [trdeg_adjoin_eq_cRk]
  exact ((matroid F E).cRk_le_cardinalMk _).trans mk_range_le

theorem trdeg_adjoin_of_ai (h : AlgebraicIndependent F a) :
    Algebra.trdeg F (adjoin F (range a)) = #I :=
  le_antisymm (trdeg_adjoin_le ..) (by
    rw [trdeg_adjoin_eq_cRk]; exact mk_le_cRk h (mem_range_self))

theorem ai_of_le_trdeg [Finite I] (h : #I ≤ Algebra.trdeg F (adjoin F (range a))) :
    AlgebraicIndependent F a := by
  rw [trdeg_adjoin_eq_cRk] at h
  obtain ⟨b, hb, hb'⟩ := exists_ai_of_le_cRk h
  choose f hf using hb'
  have he : a ∘ f = b := funext hf
  subst b
  have hi := hb.injective.of_comp
  exact (algebraicIndependent_equiv
    (Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩)).mp hb

theorem le_relDegree_iff :
    #I ≤ K.relDegree L ↔ ∃ a : I → E, AlgebraicIndependent K a ∧ ∀ i, a i ∈ L := by
  rw [relDegree_eq_cRk]
  exact ⟨exists_ai_of_le_cRk, fun ⟨_, h, hm⟩ => mk_le_cRk h hm⟩

theorem relDegree_adjoinSet_le (K : IntermediateField F E) (a : I → E) :
    K.relDegree (K.adjoinSet (range a)) ≤ #I := by
  rw [relDegree_adjoinSet]
  exact trdeg_adjoin_le ..

theorem relDegree_adjoinSet_of_ai (h : AlgebraicIndependent K a) :
    K.relDegree (K.adjoinSet (range a)) = #I := by
  rw [relDegree_adjoinSet]
  exact trdeg_adjoin_of_ai h

theorem ai_of_le_relDegree [Finite I] (h : #I ≤ K.relDegree (K.adjoinSet (range a))) :
    AlgebraicIndependent K a := by
  rw [relDegree_adjoinSet] at h
  exact ai_of_le_trdeg h

theorem mk_le_relDegree (ha : AlgebraicIndependent K a)
    (hr : ∀ i, a i ∈ (K ⊔ L).acl) : #I ≤ K.relDegree L := by
  rw [← relDegree_sup, ← relDegree_acl]
  exact le_relDegree_iff.mpr ⟨a, ha, hr⟩

theorem relDegree_le_mk (h : L ≤ (K.adjoinSet (range a)).acl) : K.relDegree L ≤ #I :=
  (relDegree_mono h).trans (by rw [relDegree_acl]; exact relDegree_adjoinSet_le ..)

theorem relDegree_of_basis (ha : AlgebraicIndependent K a)
    (hr : ∀ i, a i ∈ (K ⊔ L).acl)
    (hs : L ≤ (K.adjoinSet (range a)).acl) : K.relDegree L = #I :=
  le_antisymm (relDegree_le_mk hs) (mk_le_relDegree ha hr)

theorem exists_basis_subset (F : Type*) [Field F] [Algebra F E] (s : Set E) :
    ∃ t ⊆ s, AlgebraicIndependent F ((↑) : t → E) ∧ s ⊆ (adjoin F t).acl := by
  obtain ⟨t, h⟩ := (matroid F E).exists_isBasis s
  refine ⟨t, h.subset, matroid_indep.mp h.indep, ?_⟩
  rw [← matroid_closure]
  exact h.subset_closure

theorem exists_basis_subset' (K : IntermediateField F E) (s : Set E) :
    ∃ t ⊆ s, AlgebraicIndependent K ((↑) : t → E) ∧ s ⊆ (K.adjoinSet t).acl :=
  exists_basis_subset K s

theorem exists_rel_basis (K L : IntermediateField F E) :
    ∃ (I : Type u) (a : I → E), AlgebraicIndependent K a ∧ (∀ i, a i ∈ L) ∧
      L ≤ (K.adjoinSet (range a)).acl ∧ K.relDegree L = #I := by
  obtain ⟨t, ht, hi, hs⟩ := exists_basis_subset' K L
  have he : L ≤ (K.adjoinSet (range ((↑) : t → E))).acl := by rw [Subtype.range_coe]; exact hs
  exact ⟨t, _, hi, fun x => ht x.2, he, relDegree_of_basis hi
    (fun x => (show L ≤ (K ⊔ L).acl from le_sup_right.trans (le_acl _)) (ht x.2)) he⟩

theorem tb_iff {J : Type*} {b : J → E} :
    IsTranscendenceBasis F b ↔ AlgebraicIndependent F b ∧ (adjoin F (range b)).acl = ⊤ := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic,
    ← isAlgebraic_adjoin_iff_top]
  refine and_congr_right fun _ => ?_
  rw [eq_top_iff]
  exact ⟨fun h x _ => mem_acl.mpr (h.1 x), fun h => ⟨fun _ => mem_acl.mp (h trivial)⟩⟩

theorem exists_tb_sum {J : Type*} {b : J → E} (h : AlgebraicIndependent F b) :
    ∃ s : Set E, IsTranscendenceBasis F (Sum.elim b ((↑) : s → E)) := by
  obtain ⟨s, _, hi, hs⟩ := exists_basis_subset' (adjoin F (range b)) univ
  refine ⟨s, tb_iff.mpr ⟨ai_sum_iff.mpr ⟨h, hi⟩, ?_⟩⟩
  rw [Set.Sum.elim_range, Subtype.range_coe, adjoin_union, ← adjoinSet_eq]
  exact top_unique hs

theorem relDegree_map {B : Type u} [Field B] [Algebra F B]
    (f : E →ₐ[F] B) (K L : IntermediateField F E) :
    (K.map f).relDegree (L.map f) = K.relDegree L := by
  obtain ⟨I, a, ha,hm,hs,hr⟩ := exists_rel_basis K L
  rw [hr]
  apply relDegree_of_basis ((ai_map_iff f).mpr ha)
  · intro i
    apply le_acl
    exact (show L.map f ≤ _ from le_sup_right) ⟨a i, hm i, rfl⟩
  rw [range_comp, ← map_adjoinSet]
  exact (map_mono f hs).trans (map_acl_le ..)

/-! ## Changing generators -/

theorem _root_.AlgebraicIndependent.replace_finite [Finite I] {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ i, IsAlgebraic (adjoin F (range b)) (a i)) :
    AlgebraicIndependent F b := by
  apply ai_of_le_trdeg
  rw [← bot_relDegree]
  apply mk_le_relDegree (ai_bot.mpr ha)
  rw [bot_sup_eq]
  exact fun i => mem_acl.mpr (h i)

/-- The replacement may mix variables in any growing finite blocks. -/
theorem _root_.AlgebraicIndependent.replace_blocks {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ s : Set I, s.Finite → ∃ t, s ⊆ t ∧ t.Finite ∧
      ∀ i ∈ t, IsAlgebraic (adjoin F (b '' t)) (a i)) :
    AlgebraicIndependent F b := by
  refine algebraicIndependent_of_finite_type fun s hs => ?_
  obtain ⟨t, ht, hf, hm⟩ := h s hs
  have := hf.to_subtype
  have hb : AlgebraicIndependent F (fun i : t => b i) :=
    (ha.comp ((↑) : t → I) Subtype.val_injective).replace_finite (by
      rw [← image_eq_range]; exact fun i => hm i i.2)
  exact hb.comp (Set.inclusion ht) (Set.inclusion_injective ht)

theorem _root_.AlgebraicIndependent.replace_singletons {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ i, IsAlgebraic F⟮b i⟯ (a i)) :
    AlgebraicIndependent F b :=
  ha.replace_blocks fun s hs => ⟨s, subset_rfl, hs, fun i hi =>
    (h i).mono_base (adjoin.mono _ _ _ (singleton_subset_iff.mpr (mem_image_of_mem _ hi)))⟩

end IntermediateField
