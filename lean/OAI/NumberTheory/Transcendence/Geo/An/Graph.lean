module

public import OAI.NumberTheory.Transcendence.Geo.An.ChowSpec
public import OAI.NumberTheory.Transcendence.Geo.An.Eval
import OAI.NumberTheory.Transcendence.Geo.An.SmoothUniversal
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced

/-!
# Algebraization via the graph

* If source is smooth and target proper, it's enough to cut out the graph
  topologically: prove `range (embed u)` consists precisely of the complex
  points lying in a certain Zariski closed subset.
* Application to extension of rational maps: a continuous extension
  is algebraic.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry Scheme Hom Set

namespace OAI.NumberTheory.Transcendence.Analytic.Graph

variable {k : Type} [Field k] {X Y : Scheme.{0}} {π : X ⟶ Sp k} {ρ : Y ⟶ Sp k}
    {s : (Sp k).pt ℂ}

/-- On points over `s`, the function comes from a morphism. -/
def Algebraizes (u : π.An s → ρ.An s) : Prop :=
  ∃ (f : X ⟶ Y) (w : f ≫ ρ = π), f.an w = u

section

variable (π ρ s) in
def eqv : (pullback.fst π ρ ≫ π).An s ≃ₜ π.An s × ρ.An s :=
  (IsPullback.of_hasPullback π ρ).anProdHomeomorph rfl

def embed (u : π.An s → ρ.An s) (x : π.An s) : (pullback.fst π ρ ≫ π).An s :=
  (eqv π ρ s).symm (x, u x)

variable (u : π.An s → ρ.An s)

lemma eqv_embed (x) : eqv π ρ s (embed u x) = (x, u x) :=
  (eqv π ρ s).apply_symm_apply _

lemma fst_embed (x) : (pullback.fst π ρ).pt (embed u x).1 = x.1 :=
  congrArg (fun p => p.1.1) (eqv_embed u x)

lemma snd_embed (x) : (pullback.snd π ρ).pt (embed u x).1 = (u x).1 :=
  congrArg (fun p => p.2.1) (eqv_embed u x)

lemma continuous_embed (hu : Continuous u) : Continuous (embed u) :=
  (eqv π ρ s).symm.continuous.comp (continuous_id.prodMk hu)

lemma holEmbedding_embed (hu : ∀ x, HolAt u x) : HolEmbedding (embed u) := by
  let h := IsPullback.of_hasPullback π ρ
  have he : HolEmbedding (eqv π ρ s).symm := HolEmbedding.ofHomeomorph _
    (h.regAt_anProdHomeomorph_symm rfl) (h.regAt_anProdHomeomorph rfl)
  exact he.comp (HolEmbedding.id.prodMk hu)

lemma closed_embed [IsSeparated ρ] (hu : Continuous u) : IsClosed (range (embed u)) := by
  have hr : range (embed u) =
      {y | (eqv π ρ s y).2 = u (eqv π ρ s y).1} := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [mem_ofPred, eqv_embed]
    · intro y hy
      exact ⟨_, (eqv π ρ s).injective ((eqv_embed u _).trans (Prod.ext rfl hy.symm))⟩
  rw [hr]
  exact isClosed_eq (eqv π ρ s).continuous.snd (hu.comp (eqv π ρ s).continuous.fst)

end

lemma algebraizes_of_closed [Smooth π] [IsProper ρ] (u : π.An s → ρ.An s)
    {S : Set ↥(pullback π ρ : Scheme)} (hS : IsClosed S)
    (hr : range (embed u) = ((pullback.fst π ρ ≫ π).anSupport s) ⁻¹' S) :
    Algebraizes u := by
  have : CharZero k := letI := s.toRingHom.toAlgebra; CharZero.of_module ℂ
  let I := IdealSheafData.vanishingIdeal ⟨S, hS⟩
  let i := I.subschemeι
  let f := i ≫ pullback.fst π ρ
  let E : (f ≫ π).An s → (pullback.fst π ρ ≫ π).An s := i.an (Category.assoc ..).symm
  have he : range E = range (embed u) := by
    unfold E
    rw [hr, range_an_support, I.range_subschemeι]
    simp [I]
  have him (z : (f ≫ π).An s) : E z = embed u (f.an rfl z) := by
    obtain ⟨x, hx⟩ := he.subset (mem_range_self z)
    have hxe : x = f.an rfl z :=
      Subtype.ext ((fst_embed u x).symm.trans (by rw [hx, an_val, ← pt.pt_comp]; rfl))
    exact hxe ▸ hx.symm
  have : IsIso f := by
    refine iso_of_geom_bijective_proper π f s ?_ ?_
    · intro z z' h
      have hh : f.an (s := s) rfl z = f.an rfl z' := Subtype.ext h
      have hE : E z = E z' := by rw [him, him, hh]
      exact Subtype.ext (i.pt_injective (congrArg Subtype.val hE))
    · intro x
      obtain ⟨z, hz⟩ := he.symm.subset (mem_range_self x)
      refine ⟨z.1, ?_⟩
      rw [← fst_embed u x, ← hz, an_val, ← pt.pt_comp]
  let g := inv f ≫ i ≫ pullback.snd π ρ
  have w : g ≫ ρ = π := by
    simp only [g, Category.assoc, ← pullback.condition]
    rw [← Category.assoc i, IsIso.inv_hom_id_assoc]
  refine ⟨g, w, ?_⟩
  funext x
  obtain ⟨z, hz⟩ := he.symm.subset (mem_range_self x)
  apply Subtype.ext
  rw [an_val, ← snd_embed u x, ← fst_embed u x, ← hz, an_val,
    ← pt.pt_comp, ← pt.pt_comp, ← pt.pt_comp]
  simp [g, ← Category.assoc]

private lemma isoImmersion [Smooth π] (i : Y ⟶ X) [IsImmersion i]
    (h : ∀ x : π.An s, x.1.support ∈ range i) : IsIso i := by
  obtain ⟨U, Z, hU, hZ, e⟩ := i.isLocallyClosed_range
  have hopen : IsOpen (range i) := by
    have hd : Dense Z := (π.denseRange_geom s).mono (by
      rintro _ ⟨x, rfl⟩
      exact inter_subset_right (e.subset (h x)))
    rwa [e, ← hZ.closure_eq, hd.closure_eq, inter_univ]
  have hall : range i = univ := by
    by_contra hall
    obtain ⟨x, hx⟩ := π.exists_geom_of_locallyClosed s
      (nonempty_compl.mpr hall) hopen.isClosed_compl.isLocallyClosed
    exact hx (h x)
  have : Surjective i := by rwa [surjective_iff, ← Set.range_eq_univ]
  have : IsClosedImmersion i := ⟨i.isEmbedding, by rw [hall]; exact isClosed_univ⟩
  have := Smooth.isReduced π
  exact isIso_of_isClosedImmersion_of_surjective i

/-- We may replace the target by an ambient scheme. -/
theorem of_post {Z : Scheme} {τ : Z ⟶ Sp k} [Smooth π]
    {u : π.An s → ρ.An s}
    (i : Y ⟶ Z) [IsImmersion i] (wi : i ≫ τ = ρ)
    (h : Algebraizes (i.an wi ∘ u)) : Algebraizes u := by
  obtain ⟨f, wf, hf⟩ := h
  have he (x : π.An s) : f.pt x.1 = i.pt (u x).1 :=
    congrArg Subtype.val (congrFun hf x)
  have : IsIso (pullback.fst f i) := by
    refine isoImmersion (π := π) (s := s) _ (fun x => ?_)
    let y : (pullback f i).pt ℂ := ⟨pullback.lift x.1.hom (u x).1.hom
      (congrArg Scheme.pt.hom (he x))⟩
    have hy : (pullback.fst f i).pt y = x.1 := Scheme.pt.ext (pullback.lift_fst ..)
    rw [← hy, pt.support_pt]
    exact mem_range_self _
  let g := inv (pullback.fst f i) ≫ pullback.snd f i
  have e : g ≫ i = f := by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  have wg : g ≫ ρ = π := by rw [← wi, ← Category.assoc, e, wf]
  refine ⟨g, wg, funext fun x => Subtype.ext (i.pt_injective ?_)⟩
  rw [an_val, ← pt.pt_comp, e]
  exact he x

theorem extends_proper [Smooth π] [IsProper ρ] (u : π.An s → ρ.An s)
    (hu : Continuous u) {U : Scheme} (j : U ⟶ X) [IsOpenImmersion j]
    (hj : DenseRange j) (v : U ⟶ Y) (wv : v ≫ ρ = j ≫ π)
    (h : ∀ x : (j ≫ π).An s, v.an wv x = u (j.an rfl x)) :
    Algebraizes u := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  let w := pullback.lift _ _ wv.symm
  have ew : w ≫ pullback.fst π ρ ≫ π = j ≫ π := pullback.lift_fst_assoc ..
  have : IsImmersion (w ≫ pullback.fst π ρ) := by rw [pullback.lift_fst]; infer_instance
  have := IsImmersion.of_comp w (pullback.fst π ρ)
  have : QuasiCompact (w ≫ pullback.fst π ρ) := by rw [pullback.lift_fst]; infer_instance
  have := QuasiCompact.of_comp w (pullback.fst π ρ)
  refine algebraizes_of_closed (S := closure (range w)) u isClosed_closure ?_
  refine Eq.trans ?_ (closure_range_an s w ew)
  have e : w.an ew = embed u ∘ j.an rfl := by
    funext x
    apply (eqv π ρ s).injective
    rw [Function.comp_apply, eqv_embed, ← h]
    simp only [eqv, IsPullback.anProdHomeomorph_apply]
    apply Prod.ext <;> apply Subtype.ext <;>
      simp only [an_val, ← pt.pt_comp, w, pullback.lift_fst, pullback.lift_snd]
  rw [e, range_comp]
  refine Set.Subset.antisymm ?_ (closure_minimal (image_subset_range ..) (closed_embed u hu))
  rintro _ ⟨x, rfl⟩
  exact mem_closure_image (continuous_embed u hu).continuousAt
    (denseRange_an s j hj rfl x)

end OAI.NumberTheory.Transcendence.Analytic.Graph

namespace OAI.NumberTheory.Transcendence.Analytic

theorem ExtendContinuous.assemblyStep : ExtendContinuous where
  exists_morphism {k} _ σ {X Y π ρ} _ hq u hu {U} j _ hj v wv h := by
    obtain ⟨ι, hι, g, hg⟩ := hq.embedding
    let i := prod.lift ρ g
    have wi : i ≫ prod.fst = ρ := prod.lift_fst ..
    have hjv : (v ≫ i) ≫ prod.fst = j ≫ π := by rw [Category.assoc, wi, wv]
    obtain ⟨f, w, e⟩ := Graph.of_post (u := u) i wi (Graph.extends_proper _
      ((i.continuous_an wi).comp hu) j hj (v ≫ i) hjv (fun x => by
        rw [Function.comp_apply, ← h, an_comp v wv i wi]; rfl))
    refine ⟨f, w, e, ?_⟩
    have := Smooth.isReduced (j ≫ π)
    have := IsQuasiProjective.isSeparated ρ
    refine ext_geom ρ (by rw [wv, Category.assoc, w]) (j ≫ π) (Sp.pt σ) (fun x => ?_)
    rw [← e] at h
    rw [pt.pt_comp]
    exact congrArg Subtype.val (h x).symm

end OAI.NumberTheory.Transcendence.Analytic
