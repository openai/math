module

public import OAI.NumberTheory.Transcendence.Geo.An.SolEquiv
public import OAI.NumberTheory.Transcendence.Geo.An.Eval
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import Mathlib.RingTheory.FiniteType
import OAI.NumberTheory.Transcendence.CurvePeriods.Coefficient.Dictionary
import OAI.NumberTheory.Transcendence.IteratedPeriods.AffineJacobian

/-!
# Affine charts and coordinates

A finite presentation embeds the complex points of an affine chart into
coordinate space. Principal opens correspond to polynomial nonvanishing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.AffineCharts

open AlgebraicGeometry CategoryTheory Set Topology

variable {k : Type} [Field k]

structure Chart (Z : SchFT k) where
  A : Type
  [ring : CommRing A]
  [alg : Algebra k A]
  i : Sp A ⟶ Z.X
  [imm : IsOpenImmersion i]
  over : i ≫ Z.π = Sp.map (algebraMap k A)

attribute [instance] Chart.ring Chart.alg Chart.imm

variable {Z : SchFT k}

/-- Coordinates on an affine chart. -/
structure Presentation (V : Chart Z) where
  J : Type
  [fin : Fintype J]
  a : J → V.A
  gen : Function.Surjective (MvPolynomial.aeval (R := k) a)

attribute [instance] Presentation.fin

lemma chart_exists {x : Z.X} {U : Set Z.X} (op : IsOpen U) (h : x ∈ U) :
    ∃ V : Chart Z, x ∈ range V.i ∧ range V.i ⊆ U := by
  obtain ⟨W,w,hx,sub⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨_,op⟩) h
  let i : Sp Γ(Z.X, W) ⟶ Z.X := w.fromSpec
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion w.fromSpec)
  let := (Sp.pre (i ≫ Z.π)).toAlgebra
  refine ⟨{ A := Γ(Z.X, W), i := i, over := (Sp.map_pre _).symm }, ?_⟩
  change x ∈ range w.fromSpec ∧ range w.fromSpec ⊆ U
  rw [w.range_fromSpec]
  exact ⟨hx, sub⟩

variable (V : Chart Z)

instance Chart.finiteType : Algebra.FiniteType k V.A :=
  have : LocallyOfFiniteType (Sp.map (algebraMap k V.A)) := by rw [← V.over]; infer_instance
  RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp this)

lemma Chart.exists_presentation_extending {ι : Type} [Fintype ι] (a : ι → V.A) :
    ∃ (G : Presentation V) (π : ι → G.J), a = G.a ∘ π := by
  classical
  obtain ⟨s,h⟩ := Algebra.FiniteType.out (R := k) (A := V.A)
  refine ⟨⟨ι ⊕ s, Sum.elim a Subtype.val, ?_⟩, Sum.inl, rfl⟩
  rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range, eq_top_iff, ← h]
  exact Algebra.adjoin_mono (fun x hx => ⟨Sum.inr ⟨x,hx⟩,rfl⟩)

lemma Chart.exists_presentation : Nonempty (Presentation V) :=
  ⟨(V.exists_presentation_extending (ι := Empty) Empty.elim).choose⟩

variable [Algebra k ℂ]

/-- Complex points with chosen base. -/
abbrev Points (Z : SchFT k) := Z.pt (Sp.pt (algebraMap k ℂ))
def supp (x : Points Z) : Z.X := x.val.support
abbrev Chart.Soln := Sol (algebraMap k ℂ) V.A

namespace Chart

def eval : V.Soln → Points Z :=
  V.i.an V.over ∘ Sol.ptHomeo _ _

lemma eval_val (x : V.Soln) : (V.eval x).val = V.i.pt x.pt := rfl

lemma emb : IsOpenEmbedding V.eval :=
  (V.i.isOpenEmbedding_an V.over).comp (Sol.ptHomeo _ _).isOpenEmbedding

lemma mem_range {x : Points Z} : x ∈ range V.eval ↔ supp x ∈ range V.i := by
  rw [eval, (Sol.ptHomeo _ _).surjective.range_comp, Scheme.Hom.range_an_support]
  rfl

end Chart

namespace Presentation

variable {V} (G : Presentation V)

def read (x : V.Soln) : G.J → ℂ := x ∘ G.a

def dom : Set (G.J → ℂ) := range G.read

open MvPolynomial

lemma equations {w} :
    w ∈ G.dom ↔ ∀ p : MvPolynomial G.J k, aeval G.a p = 0 → aeval w p = 0 := by
  rw [← mem_coordinatePoints_iff G.gen]
  exact ⟨fun ⟨x,e⟩ => ⟨Sol.equivAlgHom x,e⟩, fun ⟨x,e⟩ => ⟨Sol.equivAlgHom.symm x,e⟩⟩

lemma read_emb : IsEmbedding G.read :=
  CurvePeriods.Coefficient.coordinates_embed G.a (by rw [← aeval_range,AlgHom.range_eq_top]; exact G.gen)

def span : V.Soln ≃ₜ G.dom := G.read_emb.toHomeomorph

def eval : G.dom → Points Z := V.eval ∘ G.span.symm

lemma eval_span (x : V.Soln) : G.eval (G.span x) = V.eval x :=
  congrArg V.eval (G.span.symm_apply_apply x)

lemma emb : IsOpenEmbedding G.eval := V.emb.comp G.span.symm.isOpenEmbedding

lemma range_eval : range G.eval = range V.eval := G.span.symm.surjective.range_comp V.eval

section Basic

variable (p : MvPolynomial G.J k)

def basic : Set Z.X := V.i '' (PrimeSpectrum.basicOpen (aeval G.a p) : Set (PrimeSpectrum V.A))

omit [Algebra k ℂ] in
lemma isOpen_basic : IsOpen (G.basic p) :=
  V.i.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.basicOpen _).isOpen

lemma basic_span (x : V.Soln) :
    supp (G.eval (G.span x)) ∈ G.basic p ↔ aeval (G.span x).val p ≠ 0 := by
  erw [G.eval_span, supp, V.eval_val, Scheme.pt.support_pt, basic,
    V.i.isOpenEmbedding.injective.mem_set_image]
  refine (Sp.complex_support_mem x.pt _).trans ?_
  rw [Sol.toRingHom_pt]
  have e := DFunLike.congr_fun (comp_aeval G.a (Sol.equivAlgHom x)) p
  exact (show x.toRingHom (aeval G.a p) = aeval (G.span x).val p from e) ▸ Iff.rfl

lemma mem_basic (w : G.dom) :
    supp (G.eval w) ∈ G.basic p ↔ aeval w.val p ≠ 0 := by
  obtain ⟨x,rfl⟩ := G.span.surjective w
  exact G.basic_span p x

lemma pre_basic :
    supp ⁻¹' G.basic p = G.eval '' {w | aeval w.val p ≠ 0} := by
  ext x
  constructor
  · intro hx
    have : x ∈ range G.eval := G.range_eval.symm.subset <| V.mem_range.mpr
      (image_subset_range _ _ hx)
    obtain ⟨w,rfl⟩ := this
    exact ⟨w,(G.mem_basic p w).mp hx,rfl⟩
  · rintro ⟨w,h,rfl⟩
    exact (G.mem_basic p w).mpr h

end Basic

omit [Algebra k ℂ] in
lemma refine_basic {x : Z.X} (hx : x ∈ range V.i)
    {o : Set Z.X} (op : IsOpen o) (hx' : x ∈ o) :
    ∃ p, x ∈ G.basic p ∧ G.basic p ⊆ o := by
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨_,⟨r,rfl⟩,hy,s⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens (R := V.A) |>.exists_subset_of_mem_open
      (a := y) hx' (op.preimage V.i.continuous)
  obtain ⟨p,rfl⟩ := G.gen r
  exact ⟨p, ⟨y,hy,rfl⟩, image_subset_iff.mpr s⟩

end Presentation

lemma eval_exists (x : Points Z) : ∃ V : Chart Z, x ∈ range V.eval := by
  obtain ⟨V,h,_⟩ := chart_exists isOpen_univ (mem_univ (supp x))
  exact ⟨V,V.mem_range.mpr h⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods.AffineCharts
