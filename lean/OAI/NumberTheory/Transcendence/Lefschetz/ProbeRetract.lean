module

public import OAI.NumberTheory.Transcendence.Lefschetz.Rigid
public import OAI.NumberTheory.Transcendence.Lefschetz.SpaceCart
import OAI.NumberTheory.Transcendence.Lefschetz.MoveFlow
import OAI.NumberTheory.Transcendence.Geo.Betti.Prism

/-! # Deformation retraction of probes

We prove that movements of fibres give cohomology isomorphisms as
needed to show rigidity.
-/

open CategoryTheory Set Topology
open scoped unitInterval

noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- `a` is a deformation retract in a way that preserves a subset `s`. -/
@[expose] public def RetractsWith (s a : Set X) : Prop :=
  ∃ F : I × X → X, Continuous F ∧ (∀ x, F (0, x) = x) ∧
    (∀ t x, F (t, x) ∈ s ↔ x ∈ s) ∧
    (∀ t x, x ∈ a → F (t, x) = x) ∧ (∀ x, F (1, x) ∈ a)

variable {s a : Set X}

public lemma RetractsWith.retraction (h : RetractsWith s a)
    (i : C(Y, X)) (e : IsEmbedding i) (eq : range i = a) :
    ∃ r : C(X, Y), r.comp i = .id Y ∧
      (∀ x, i (r x) ∈ s ↔ x ∈ s) ∧ (i.comp r).Homotopic (.id X) := by
  subst a
  obtain ⟨F, c, f₀, mem, fix, f₁⟩ := h
  choose r er using f₁
  have cr : Continuous r := e.continuous_iff.mpr
    ((c.comp (continuous_const.prodMk continuous_id)).congr (fun x ↦ (er x).symm))
  refine ⟨⟨r, cr⟩, ContinuousMap.ext (fun y ↦ e.injective ?_), fun x ↦ ?_, ?_⟩
  · exact (er _).trans (fix _ _ ⟨y, rfl⟩)
  · change i (r x) ∈ s ↔ _; rw [er, mem]
  · exact .symm ⟨⟨⟨F, c⟩, f₀, fun x ↦ (er x).symm⟩⟩

public lemma RetractsWith.qiso (h : RetractsWith s a)
    (i : C(Y, X)) (e : IsEmbedding i) (eq : range i = a)
    (A : Type) [AddCommGroup A] :
    (pull A i).Qiso := by
  obtain ⟨r, hr, -, hr'⟩ := h.retraction i e eq
  exact pull_qiso_homotopy r (by rw [hr]) hr'

public lemma RetractsWith.restrict (h : RetractsWith s a)
    (j : Y → X) (e : IsEmbedding j) (eq : range j = s) :
    RetractsWith ∅ (j ⁻¹' a) := by
  subst s
  obtain ⟨F, c, f₀, mem, fix, f₁⟩ := h
  choose g hg using fun p : I × Y ↦ (mem p.1 (j p.2)).mpr ⟨p.2, rfl⟩
  refine ⟨g, e.continuous_iff.mpr ?_, fun y ↦ e.injective ((hg _).trans (f₀ _)),
    fun _ _ ↦ Iff.rfl, fun t y hy ↦ e.injective ((hg _).trans (fix _ _ hy)), fun y ↦ ?_⟩
  · exact (c.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))).congr
      (fun p ↦ (hg p).symm)
  · rw [mem_preimage, hg]; exact f₁ _

end

namespace SpaceOver

attribute [local implicit_reducible] forget onSet fiber probe

variable {B T : Type} [TopologicalSpace B] [TopologicalSpace T]
    (X : SpaceOver B)

public lemma isEmbedding_ev (e : C(T, B)) (t : T) {b : B} (ht : e t = b) :
    IsEmbedding ((ev e t ht).app X) :=
  (X.topCart_ev e t ht).isEmbedding_f (.of_subsingleton _)

public lemma range_ev (e : C(T, B)) (t : T) {b : B} (ht : e t = b) :
    range ((ev e t ht).app X) = X.probeπ e ⁻¹' {t} := by
  simp only [(X.topCart_ev e t ht).range_f, range_const]

public lemma compact_probe (proper : IsProperMap X.π)
    [CompactSpace T] (e : C(T, B)) :
    CompactSpace ((probe e).obj X) :=
  isCompact_univ_iff.mp (((X.topCart_probeFst e).flip.isProperMap_f proper).isCompact_preimage
    isCompact_univ)

public lemma t2_probe (sep : IsSeparatedMap X.π) [T2Space T] (e : C(T, B)) :
    T2Space ((probe e).obj X) := by
  constructor
  intro x y ne
  by_cases eq : X.probeπ e x = X.probeπ e y
  · exact (X.topCart_probeFst e).flip.isSeparatedMap_f sep x y eq ne
  obtain ⟨_, _, o, o', hx, hy, d⟩ := t2_separation eq
  exact ⟨_, _, o.preimage (X.probeπ e).continuous, o'.preimage (X.probeπ e).continuous,
    hx, hy, d.preimage _⟩

public lemma probe_retracts (proper : IsProperMap X.π) (sep : IsSeparatedMap X.π)
    [CompactSpace T] [T2Space T]
    (s : Set X.X) (e : C(T, B)) (t : T) (ht : Collapses t)
    (move : ∀ x, X.π x ∈ range e → CanMove X.π s x) :
    RetractsWith (((probeFst e).app X) ⁻¹' s) (X.probeπ e ⁻¹' {t}) := by
  let := X.compact_probe proper e
  let := X.t2_probe sep e
  exact CanMove.flow (X.probeπ e).continuous ht fun p ↦
    (move _ ⟨_, p.property.symm⟩).pullback_subtype e.continuous

public lemma probe_constant_retracts (Y : TopCat.{0}) (e : C(T, B))
    (t : T) (ht : Collapses t) :
    RetractsWith ∅ (((constant B).obj Y).probeπ e ⁻¹' {t}) := by
  obtain ⟨c, cc, c₀, c₁, ct⟩ := Collapses.iff_exists.mp ht
  let Z := (constant B).obj Y
  let mk (y : Y) (u : T) : (probe e).obj Z := ⟨((y, e u), u), rfl⟩
  have eta (p : (probe e).obj Z) : mk p.val.1.1 p.val.2 = p :=
    Subtype.ext (Prod.ext (Prod.ext rfl p.property.symm) rfl)
  refine ⟨fun w ↦ mk w.2.val.1.1 (c (w.1, w.2.val.2)), ?_, fun p ↦ ?_,
    fun _ _ ↦ Iff.rfl, fun a p h ↦ ?_, fun _ ↦ c₁ _⟩
  · unfold mk; fun_prop
  · exact (congrArg _ (c₀ _)).trans (eta _)
  · exact (congrArg _ (show c (a, p.val.2) = p.val.2 by
      rw [show p.val.2 = t from h, ct])).trans (eta _)

public lemma rigid_constant_proof (Y : TopCat.{0}) (s : C(T, B)) :
    ((constant B).obj Y).Rigid s where
  qiso A _ _ _ _ _ f t h _ ht :=
    (probe_constant_retracts Y (s.comp f) t h).qiso _
      (isEmbedding_ev _ (s.comp f) t ht) (range_ev _ (s.comp f) t ht) A

public lemma rigid_embedding_proof {X Y : SpaceOver B}
    (j : X ⟶ Y) (emb : IsEmbedding j.hom)
    (proper : IsProperMap Y.π) (sep : IsSeparatedMap Y.π)
    {s : C(T, B)} (move : ∀ y, Y.π y ∈ range s → CanMove Y.π (range j.hom) y) :
    X.Rigid s where
  qiso A _ _ _ _ _ f t h _ ht := by
    let e := s.comp f
    have r := Y.probe_retracts proper sep (range j.hom) e t h
      (fun y hy ↦ move y (range_comp_subset_range f s hy))
    have cart := topCart_probe_map j e
    have r' : RetractsWith ∅ (X.probeπ e ⁻¹' {t}) :=
      r.restrict _ (cart.isEmbedding_f emb) cart.range_f
    exact r'.qiso _ (X.isEmbedding_ev e t ht) (X.range_ev e t ht) A

end SpaceOver
end OAI.NumberTheory.Transcendence.Betti
