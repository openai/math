module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced

/-!
# Splitting SNC labels

A label can be split into disjoint pieces without changing the SNC
property. Over a field, we can split into irreducible labels (assuming
quasi-compact to ensure finiteness). We can also compute equations of
all Cartier divisors supported in the union as monomials in the labels.
-/

public section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme
open IdealSheafData

universe u
variable {X Y : Scheme.{u}}
variable {ι κ μ : Type*}

namespace IdealSheafData

/-- Split labels `D i` into disjoint pieces `E j`. -/
structure Splitting (D : ι → X.IdealSheafData) (E : κ → X.IdealSheafData) (p : κ → ι) : Prop where
  mem_iff (i) (x : X) : x ∈ (D i).support ↔ ∃ j, p j = i ∧ x ∈ (E j).support
  unique {j j' x} : p j = p j' → x ∈ (E j).support → x ∈ (E j').support → j = j'
  stalk {j x} : x ∈ (E j).support → (E j).stalk x = (D (p j)).stalk x

namespace Splitting

variable {D : ι → X.IdealSheafData} {E : κ → X.IdealSheafData} {p : κ → ι}

lemma sum_right (h : Splitting D E p) (H : μ → X.IdealSheafData) :
    Splitting (Sum.elim H D) (Sum.elim H E) (Sum.map id p) where
  mem_iff i x := by cases i <;> simp [h.mem_iff]
  unique {j j' x} := by
    cases j <;> cases j' <;> simp
    · exact fun h _ _ => h
    · exact h.unique
  stalk {j x} := by cases j <;> simp; exact h.stalk

lemma forall_notMem (h : Splitting D E p) (x : X) :
    (∀ i, x ∉ (D i).support) ↔ ∀ j, x ∉ (E j).support :=
  ⟨fun g j hx => g _ ((h.mem_iff _ x).mpr ⟨j,rfl,hx⟩), fun g i hx => by
    obtain ⟨j,-,hj⟩ := (h.mem_iff _ x).mp hx
    exact g j hj⟩

lemma prod (h : Splitting D E p) (i : ι) (s : Finset κ)
    (hs : ∀ j, j ∈ s ↔ p j = i) :
    D i = ∏ j ∈ s, E j := by
  refine ext_stalk fun x => ?_
  by_cases hx : x ∈ (D i).support
  · obtain ⟨j,rfl,hj⟩ := (h.mem_iff _ x).mp hx
    rw [stalk_prod,Finset.prod_eq_single_of_mem j ((hs _).mpr rfl),h.stalk hj]
    intro k hk ne
    rw [Ideal.one_eq_top]
    exact not_ne_iff.mp (fun e => ne (h.unique ((hs _).mp hk)
      ((mem_support_iff_stalk_ne_top _).mpr e) hj))
  · have hy : x ∉ (∏ j ∈ s, E j).support := by
      simpa [mem_support_prod,hs,h.mem_iff] using hx
    simp [mem_support_iff_stalk_ne_top] at hx hy
    rw [stalk_prod]
    exact hx.trans hy.symm

open Filter Topology

lemma eventually_stalk [Finite κ] (h : Splitting D E p) {j : κ} {x : X}
    (hx : x ∈ (E j).support) :
    ∀ᶠ y in 𝓝 x, (E j).stalk y = (D (p j)).stalk y := by
  have hev : ∀ᶠ y in 𝓝 x, ∀ k, y ∈ (E k).support → x ∈ (E k).support := by
    rw [eventually_all]
    intro k
    by_cases hk : x ∈ (E k).support
    · exact .of_forall (fun _ _ => hk)
    · filter_upwards [(E k).support.isClosed.isOpen_compl.mem_nhds hk] with y hy
      exact fun g => False.elim (hy g)
  filter_upwards [hev] with y hy
  by_cases he : y ∈ (E j).support
  · exact h.stalk he
  · have hd : y ∉ (D (p j)).support := by
      rw [h.mem_iff]
      rintro ⟨k,hk,g⟩
      exact he (h.unique hk (hy k g) hx ▸ g)
    simp [mem_support_iff_stalk_ne_top] at he hd
    exact he.trans hd.symm

lemma sncAt_iff [Finite ι] [Finite κ] (h : Splitting D E p) {f : X ⟶ Y} {x : X} :
    f.SNCAt x D ↔ f.SNCAt x E := by
  constructor
  · intro hd
    exact hd.of_eventually_eq (e := fun j => p j)
      (fun j j' he => Subtype.ext (h.unique he j.property j'.property))
      (fun j => h.eventually_stalk j.property)
  · intro he
    choose q hq hm using fun i : Hom.active x D => (h.mem_iff _ _).mp i.property
    exact he.of_eventually_eq (e := q)
      (fun i i' e => Subtype.ext (by rw [← hq i, ← hq i', e]))
      (fun i => (h.eventually_stalk (hm i)).mono (by rw [hq i]; exact fun _ => Eq.symm))

lemma snc_iff [Finite ι] [Finite κ] (h : Splitting D E p) {f : X ⟶ Y} :
    f.SNC D ↔ f.SNC E := by
  simp only [Hom.snc_iff,h.sncAt_iff]

lemma reindex (h : Splitting D E p) (e : μ ≃ κ) : Splitting D (E ∘ e) (p ∘ e) where
  mem_iff i x := (h.mem_iff i x).trans (e.exists_congr_right.symm)
  unique he hx hy := e.injective (h.unique he hx hy)
  stalk hx := h.stalk hx

lemma comap (h : Splitting D E p) (g : Y ⟶ X) :
    Splitting (fun i => (D i).comap g) (fun j => (E j).comap g) p where
  mem_iff i x := by simp only [support_comap]; exact h.mem_iff i (g x)
  unique {j _ x} := by simp only [support_comap]; exact h.unique (x := g x)
  stalk {j x} hx := by
    rw [support_comap] at hx
    rw [stalk_comap,stalk_comap,h.stalk (x := g x) hx]

end Splitting

lemma exists_open_piece (I : X.IdealSheafData) (U : I.subscheme.Opens)
    (hu : IsClosed (U : Set I.subscheme)) :
    ∃ J : X.IdealSheafData, (J.support : Set X) = I.subschemeι '' U ∧
      ∀ x ∈ J.support, J.stalk x = I.stalk x := by
  have : IsClosedImmersion U.ι := .of_isPreimmersion _ (by rwa [U.range_ι])
  let i := U.ι ≫ I.subschemeι
  refine ⟨i.ker, ?_, ?_⟩
  · rw [Hom.support_ker,i.isClosedEmbedding.isClosed_range.closure_eq]
    change Set.range (I.subschemeι ∘ U.ι) = _
    rw [Set.range_comp,U.range_ι]
  · intro x hx
    obtain ⟨y,rfl⟩ := (i.mem_support_ker _).mp hx
    have e : I.stalk (i y) = RingHom.ker (I.subschemeι.mapOs (U.ι y)) := by
      simpa using! I.subschemeι.stalk_ker (U.ι y)
    rw [Hom.stalk_ker,e]
    unfold i
    rw [Hom.comp_mapOs]
    exact RingHom.ker_comp_of_injective _ (U.ι.bijective_mapOs_flat y).injective

lemma exists_splitting [Finite ι] [IsNoetherian X] (D : ι → X.IdealSheafData)
    (hd : ∀ i z, IsDomain ((D i).subscheme.Os z)) :
    ∃ (n : ℕ) (E : Fin n → X.IdealSheafData) (p : Fin n → ι), Splitting D E p ∧
      ∀ j, IsIrreducible ((E j).support : Set X) := by
  have (i : ι) : IsNoetherian (D i).subscheme := by
    have := LocallyOfFiniteType.isLocallyNoetherian (D i).subschemeι
    have : CompactSpace (D i).subscheme :=
      (D i).subschemeι.isClosedEmbedding.compactSpace
    exact {}
  have (i : ι) : Finite (irreducibleComponents (D i).subscheme) :=
    NoetherianSpace.finite_irreducibleComponents
  choose J hJ hs using fun (i : ι) (z : irreducibleComponents (D i).subscheme) =>
    exists_open_piece (D i) ⟨z.val,(isClopen_component (hd i) z.property).isOpen⟩
      (isClopen_component (hd i) z.property).isClosed
  let A := Σ i : ι, irreducibleComponents (D i).subscheme
  let E : A → X.IdealSheafData := fun a => J a.1 a.2
  have hr (i z) : ((J i z).support : Set X) = (D i).subschemeι '' z.val := hJ i z
  have split : Splitting D E Sigma.fst := by
    refine ⟨?_,?_,fun hx => hs _ _ _ hx⟩
    · intro i x
      constructor
      · intro hx
        obtain ⟨y,rfl⟩ := (D i).range_subschemeι.ge hx
        exact ⟨⟨i,⟨_,irreducibleComponent_mem_irreducibleComponents y⟩⟩,rfl,
          (hr i _).ge ⟨y,mem_irreducibleComponent,rfl⟩⟩
      · rintro ⟨⟨_,z⟩,rfl,hx⟩
        obtain ⟨y,-,rfl⟩ := (hr _ z).le hx
        exact range_subschemeι _ |>.le (Set.mem_range_self _)
    · rintro ⟨i,z⟩ ⟨i',z'⟩ x (h : i = i') hx hx'
      subst i'
      obtain ⟨y,hy,rfl⟩ := (hr i z).le hx
      obtain ⟨y',hy',he⟩ := (hr i z').le hx'
      obtain rfl := (D i).subschemeι.isEmbedding.injective he
      have : z = z' := Subtype.ext
        ((connectedComponent_eq (hd i) z.property hy).symm.trans
          (connectedComponent_eq (hd i) z'.property hy'))
      subst z'
      rfl
  let e := (Finite.equivFin A).symm
  refine ⟨_,_,_,split.reindex e,fun j => ?_⟩
  change IsIrreducible ((J _ (e j).2).support : Set X)
  rw [hr]
  exact (e j).2.property.1.image _ (Hom.continuous _).continuousOn

end IdealSheafData

namespace Hom.SNC

lemma smooth_label {f : X ⟶ Y} {D : ι → X.IdealSheafData}
    (h : f.SNC D) (i : ι) : Smooth ((D i).subschemeι ≫ f) :=
  (smoothIdeal_iff.mp (h.smoothIdeal_mem i)).1

variable {k : Type u} [Field k] {f : X ⟶ Sp k} {D : ι → X.IdealSheafData}

lemma reduced_label (h : f.SNC D) (i : ι) : IsReduced (D i).subscheme :=
  have := h.smooth_label i
  Smooth.isReduced ((D i).subschemeι ≫ f)

lemma split [CompactSpace X] (h : f.SNC D) :
    ∃ (n : ℕ) (E : Fin n → X.IdealSheafData) (p : Fin n → ι),
      f.SNC E ∧ (∀ j, IsIrreducible ((E j).support : Set X)) ∧ Splitting D E p := by
  have := h.finite
  have := h.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := {}
  obtain ⟨n,E,p,g,r⟩ := exists_splitting D (fun i =>
    have := h.smooth_label i
    ((D i).subschemeι ≫ f).isDomain_os)
  exact ⟨n,E,p,g.snc_iff.mp h,r,g⟩

lemma split_right [CompactSpace X] {H : κ → X.IdealSheafData}
    (h : f.SNC (Sum.elim H D)) :
    ∃ (n : ℕ) (E : Fin n → X.IdealSheafData) (p : Fin n → ι),
      f.SNC (Sum.elim H E) ∧ (∀ j, IsIrreducible ((E j).support : Set X)) ∧ Splitting D E p := by
  have hd : f.SNC D := h.restrict Sum.inr_injective
  have := hd.finite
  have := (h.restrict Sum.inl_injective).finite
  obtain ⟨n,E,p,-,r,g⟩ := hd.split
  exact ⟨n,E,p,(g.sum_right H).snc_iff.mp h,r,g⟩

lemma card_active_le (h : f.SNC D) (x : X) :
    Nat.card (active x D) ≤ Order.coheight x := by
  obtain ⟨z,hz,he⟩ := h.coord x
  have := hz.smoothAt.isRegularLocalRing
  exact hz.card_le_coheight_of_regular (fun i =>
    ((mem_support_iff_stalk_le _).mp i.property) ((he i).ge (Ideal.subset_span rfl)))

lemma unique_of_coheight (h : f.SNC D) {x : X} (hx : Order.coheight x = 1)
    {i j : ι} (hi : x ∈ (D i).support) (hj : x ∈ (D j).support) : i = j := by
  have := h.finite
  have g := h.card_active_le x
  rw [hx] at g
  have : Subsingleton (active x D) := Finite.card_le_one_iff_subsingleton.mp (by exact_mod_cast g)
  exact congrArg Subtype.val (Subsingleton.elim (⟨i,hi⟩ : active x D) ⟨j,hj⟩)

lemma cartierLabels (h : f.SNC D)
    (ir : ∀ i, IsIrreducible ((D i).support : Set X)) :
    CartierLabels D (fun i => (ir i).genericPoint) := by
  have := h.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have g (i) := (ir i).isGenericPoint_genericPoint (D i).support.isClosed
  refine ⟨h.isCartier,h.reduced_label,g, fun i j e => ?_⟩
  have hx : Maximal (· ∈ (D i).support) (ir i).genericPoint :=
    ⟨(g i).mem,fun _ hy _ => (g i).specializes hy⟩
  exact h.unique_of_coheight ((h.isCartier i).coheight hx) hx.1 (by rw [e]; exact (g j).mem)

lemma exists_decomposition [Fintype ι] (h : f.SNC D)
    (ir : ∀ i, IsIrreducible ((D i).support : Set X)) (I : X.IdealSheafData)
    (hp : ∀ x, ∃ a, I.stalk x = Ideal.span {a})
    (hs : (I.support : Set X) = ⋃ i, ((D i).support : Set X)) :
    ∃ m : ι → ℕ, (∀ i, 0 < m i) ∧ I = ∏ i, D i ^ m i :=
  have := h.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian f
  (h.cartierLabels ir).exists_decomposition hp hs

end Hom.SNC

end AlgebraicGeometry.Scheme
