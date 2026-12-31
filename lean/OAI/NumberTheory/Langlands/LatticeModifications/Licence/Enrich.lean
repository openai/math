module

public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Span
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Resolving on basis presentations of linearly enriched quivers -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence

open CategoryTheory DG

variable {G H : Graph}
variable {C : Type} [Category* C] [Preadditive C] [CategoryTheory.Linear ℚ C]

/-- An arrow space with representative edges. -/
structure EdgeSpace (E : Type) where
  V : Type
  [add : AddCommGroup V]
  [mod : Module ℚ V]
  vec : E → V
  represents : ∀ x : V, x ≠ 0 → ∃ e, vec e = x

attribute [instance] EdgeSpace.add EdgeSpace.mod

/-- Arrow spaces with representative edges. -/
abbrev Enrichment (G : Graph) := ∀ i j, EdgeSpace (G.edge i j)

/-- Action factors linearly. -/
def Acts (g : G.Rep C) (E : Enrichment G) : Prop :=
  ∀ i j, ∃ f : (E i j).V →ₗ[ℚ] (g.obj i ⟶ g.obj j),
    ∀ e, f ((E i j).vec e) = g.map e

variable {g g' : G.Rep C} {E : Enrichment G}

def Enrichment.pre (E : Enrichment G) (u : H.Map G)
    (s : ∀ i j, Function.Surjective (u.map (i := i) (j := j))) :
    Enrichment H := fun i j =>
  { E (u.obj i) (u.obj j) with
    vec := fun e => (E _ _).vec (u.map e)
    represents := by
      intro x hx
      obtain ⟨e, h⟩ := (E _ _).represents x hx
      obtain ⟨d, rfl⟩ := s i j e
      exact ⟨d, h⟩ }

lemma Acts.pre (h : Acts g E) (u : H.Map G) (s) :
    Acts (g.pre u) (E.pre u s) := by
  intro i j
  obtain ⟨f,m⟩ := h (u.obj i) (u.obj j)
  exact ⟨f, fun _ => m _⟩

lemma Acts.congr (h : Acts g E) (e : g ≅ g') : Acts g' E := by
  intro i j
  obtain ⟨f,m⟩ := h i j
  refine ⟨{
    toFun := fun x => e.inv.app i ≫ f x ≫ e.hom.app j
    map_add' := by intro x y; simp
    map_smul' := by intro x y; simp
  }, ?_⟩
  intro a
  change e.inv.app i ≫ _ ≫ e.hom.app j = _
  rw [m, e.hom.naturality]
  have l : e.inv.app i ≫ e.hom.app i = 𝟙 _ :=
    congrArg (fun u : g' ⟶ g' => u.app i) e.inv_hom_id
  rw [← Category.assoc, l, Category.id_comp]

lemma Acts.post (h : Acts g E)
    {D : Type} [Category* D] [Preadditive D] [CategoryTheory.Linear ℚ D]
    (F : C ⥤ D) [F.Linear ℚ] [F.Additive] :
    Acts (g.post F) E := by
  intro i j
  obtain ⟨f,m⟩ := h i j
  exact ⟨(F.mapLinearMap ℚ).comp f, fun a => congrArg F.map (m a)⟩

lemma span_rat {i j} {f : g.obj i ⟶ g.obj j} (h : g.Span f) (x : ℚ) :
    g.Span (x • f) := by
  let S (a b) : AddSubgroup (g.obj a ⟶ g.obj b) := {
    carrier := {p | g.Span p}
    add_mem' := fun he hf => Graph.Rep.Span.add he hf
    zero_mem' := Graph.Rep.Span.zero
    neg_mem' := fun he => Graph.Rep.Span.neg he
  }
  have n : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  let e : g.obj j ≅ g.obj j := {
    hom := (x.den : ℚ) • 𝟙 _
    inv := (x.den : ℚ)⁻¹ • 𝟙 _
    hom_inv_id := by rw [Linear.smul_comp, Category.id_comp, smul_smul, mul_inv_cancel₀ n, one_smul]
    inv_hom_id := by rw [Linear.smul_comp, Category.id_comp, smul_smul, inv_mul_cancel₀ n, one_smul]
  }
  rw [← x.num_div_den, div_eq_mul_inv, mul_smul, Int.cast_smul_eq_zsmul]
  refine (S i j).zsmul_mem ?_ _
  have se : g.Span e.hom := by
    change g.Span ((x.den : ℚ) • _)
    rw [Nat.cast_smul_eq_nsmul]
    exact (S j j).nsmul_mem (Graph.Rep.Span.id j) _
  have a := h.comp (Graph.Rep.Span.inv e se)
  change g.Span (f ≫ ((x.den : ℚ)⁻¹ • 𝟙 _)) at a
  rw [Linear.comp_smul, Category.comp_id] at a
  exact a

structure BasisPresentation (E : Enrichment G) where
  index : G.Obj → G.Obj → Type
  basis (i j) : Module.Basis (index i j) ℚ (E i j).V
  pick {i j} : index i j → G.edge i j
  presents {i j} (d : index i j) : (E i j).vec (pick d) = basis i j d

namespace BasisPresentation

def usingBases (E : Enrichment G) (index : G.Obj → G.Obj → Type)
    (b : ∀ i j, Module.Basis (index i j) ℚ (E i j).V) :
    BasisPresentation E where
  index := index
  basis := b
  pick {i j} d := ((E i j).represents _ ((b i j).ne_zero d)).choose
  presents {i j} d := ((E i j).represents _ ((b i j).ne_zero d)).choose_spec

lemma exists_presentation (E : Enrichment G) : Nonempty (BasisPresentation E) :=
  ⟨usingBases E _ (fun i j => Module.Basis.ofVectorSpace ℚ (E i j).V)⟩

variable (b : BasisPresentation E)

abbrev graph : Graph := ⟨G.Obj, b.index⟩
abbrev map : b.graph.Map G := ⟨id, b.pick⟩

/-- Reading the enriched action on a basis presentation. -/
def action (k : b.graph.Rep C) (i j) : (E i j).V →ₗ[ℚ] (k.obj i ⟶ k.obj j) :=
  (b.basis i j).constr ℚ (fun d => k.map d)

lemma on_arrows (h : Acts g E) {i j} (a : G.edge i j) :
    b.action (g.pre b.map) i j ((E i j).vec a) = g.map a := by
  obtain ⟨f,m⟩ := h i j
  have he : (b.action (g.pre b.map) i j : (E i j).V →ₗ[ℚ] (g.obj i ⟶ g.obj j)) = f := by
    apply (b.basis i j).ext
    intro d
    rw [action, Module.Basis.constr_basis, ← b.presents]
    exact (m _).symm
  exact (LinearMap.congr_fun he _).trans (m a)

lemma resolves (h : Acts g E) : g.Resolves b.map := by
  apply g.resolves_of b.map id (fun _ => Iso.refl _) (fun _ => .id _) (fun _ => .id _)
  intro i j e
  let P (φ : g.obj i ⟶ g.obj j) : Prop := (g.pre b.map).Span (i := i) (j := j) φ
  change P (𝟙 _ ≫ g.map e ≫ 𝟙 _)
  rw [Category.id_comp, Category.comp_id]
  obtain ⟨f, m⟩ := h i j
  rw [← m e]
  generalize (E i j).vec e = x
  have a : x ∈ Submodule.span ℚ (Set.range (b.basis i j)) := by
    rw [Module.Basis.span_eq]
    trivial
  induction a using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, rfl⟩ := hx
    rw [← b.presents, m]
    exact Graph.Rep.Span.edge (X := g.pre b.map) d
  | zero =>
    rw [map_zero]
    exact Graph.Rep.Span.zero
  | add _ _ _ _ p q => rw [map_add]; exact p.add q
  | smul _ _ _ p => rw [map_smul]; exact span_rat p _

end BasisPresentation

end OAI.NumberTheory.Langlands.LatticeModifications.Licence
