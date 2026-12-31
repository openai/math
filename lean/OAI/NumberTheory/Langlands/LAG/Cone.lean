module

public import OAI.NumberTheory.Langlands.LAG.Line
public import OAI.NumberTheory.Langlands.LAG.Char

/-!
# Rank one in an irreducible cone monoid
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LAG

open Function Set Module

variable {k V W : Type} [Field k]
variable [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Compression or expansion along linear maps. -/
private def sandwich (q : V →ₗ[k] W) (i : W →ₗ[k] V) :
    Module.End k V →ₗ[k] Module.End k W where
  toFun T := q ∘ₗ T ∘ₗ i
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

variable [FiniteDimensional k W] [IsAlgClosed k] [Infinite k]

-- Think of `i ∘ q` as a monoid element of minimal nonzero rank; the hypothesis
-- `min` records minimality.
private lemma compress [Nontrivial W]
    (M : Set (Module.End k V))
    (hc : ZClosed k M) (hir : ZIrred k M)
    (hs : ∀ (c : k) (T), T ∈ M → c • T ∈ M)
    (hm : ∀ ⦃T U⦄, T ∈ M → U ∈ M → T * U ∈ M)
    (pulse : ∀ e ∈ M, e ≠ 0 → ∃ (v : V) (φ : V →ₗ[k] k),
      φ (e v) = 1 ∧ φ.smulRight v ∈ Submodule.span k M)
    (i : W →ₗ[k] V) (q : V →ₗ[k] W) (ne : i ∘ₗ q ≠ 0)
    (he : i ∘ₗ q ∈ M)
    (min : ∀ T : Module.End k W, sandwich i q T ∈ M → T ≠ 0 → Surjective T) :
    ∃ (x : V) (f : V →ₗ[k] k), f x = 1 ∧ f.smulRight x ∈ M := by
  let p := sandwich q i
  let S := zClosure k (p '' M)
  have cut : ∀ T ∈ S, LinearMap.det T = 0 ↔ T = 0 := by
    -- The compressed cone (even its closure) consists of zero and units.
    have sub : S ⊆ sandwich i q ⁻¹' M :=
      zClosure_minimal (image_subset_iff.mpr fun T hT => hm (hm he hT) he)
        (hc.preimage (regular_linear _))
    intro T hT
    constructor
    · contrapose!
      intro h
      have ht := min T (sub hT) h
      have ht' := LinearMap.injective_iff_surjective.mpr ht
      exact (LinearEquiv.ofBijective T ⟨ht', ht⟩).isUnit_det'.ne_zero
    · rintro rfl; rw [LinearMap.det_zero, zero_pow Module.finrank_pos.ne']
  obtain ⟨v, φ, hv, mem⟩ := pulse _ he ne
  let w := q v
  change φ (i w) = 1 at hv
  let B := p (φ.smulRight v)
  have bx (x : W) : B x = φ (i x) • w := q.map_smul _ _
  have bw : B w = w := by rw [bx,hv, one_smul]
  have nb : B ≠ 0 := fun z => one_ne_zero (by
    rw [←hv, ←bw, z]
    simp)
  obtain ⟨T,hT,pne⟩ : ∃ T ∈ M, p T ≠ 0 := by
    by_contra! h
    exact nb ((Submodule.span_le.mpr (show M ⊆ LinearMap.ker p from h)) mem)
  have line (c : k) : c • p T ∈ S :=
    subset_zClosure ⟨_, hs c _ hT, map_smul p _ _⟩
  have prop := ((hir.image (regular_linear p)).zClosure).subset_line zClosed_zClosure
    (regular_det k W) cut pne line
  -- In particular the compressed rank-one element in the span is an actual compression.
  have sub : Submodule.span k M ≤ (Submodule.span k {p T}).comap p :=
    Submodule.span_le.mpr fun _ h => Submodule.mem_span_singleton.mpr
      (prop _ (subset_zClosure ⟨_, h, rfl⟩))
  obtain ⟨U,hU,hp⟩ : ∃ U ∈ M, p U = B := by
    obtain ⟨c,hc⟩ : ∃ c : k, c • p T = B :=
      Submodule.mem_span_singleton.mp (sub mem)
    exact ⟨_, hs c _ hT, (map_smul p _ _).trans hc⟩
  have surj : Surjective B := min B (by rw [←hp]; exact hm (hm he hU) he) nb
  -- Thus W is a line.
  have dim (y : W) : φ (i y) • w = y := by
    obtain ⟨x,rfl⟩ := surj y
    rw [bx, map_smul, map_smul, hv, smul_eq_mul, mul_one]
  let f := φ ∘ₗ i ∘ₗ q ∘ₗ U
  refine ⟨i w, f, ?_, ?_⟩
  · change φ (i (p U w)) = 1
    rw [hp,bw,hv]
  · have form : f.smulRight (i w) = (i ∘ₗ q) * U := by
      ext x
      exact (map_smul i _ _).symm.trans (congrArg i (dim _))
    rw [form]
    exact hm he hU

/-- An irreducible closed cone monoid on nonzero `V`, detected by rank-one
operators in its span, contains a rank-one idempotent. -/
lemma exists_rank_one [FiniteDimensional k V] [Nontrivial V]
    (M : Set (Module.End k V))
    (hc : ZClosed k M) (hir : ZIrred k M) (hone : 1 ∈ M)
    (hs : ∀ (c : k) (T), T ∈ M → c • T ∈ M)
    (hm : ∀ ⦃T U⦄, T ∈ M → U ∈ M → T * U ∈ M)
    (pulse : ∀ e ∈ M, e ≠ 0 → ∃ (v : V) (φ : V →ₗ[k] k),
      φ (e v) = 1 ∧ φ.smulRight v ∈ Submodule.span k M) :
    ∃ (x : V) (f : V →ₗ[k] k), f x = 1 ∧ f.smulRight x ∈ M := by
  obtain ⟨e, ⟨he, ne⟩, min⟩ := (wellFounded_lt.onFun
    (f := fun e : Module.End k V => finrank k (LinearMap.range e))).has_min
      {e ∈ M | e ≠ 0} ⟨1, hone, one_ne_zero⟩
  let W := LinearMap.range e
  have : Nontrivial W := by
    by_contra! h
    exact ne (LinearMap.ext fun x =>
      congrArg W.subtype (Subsingleton.elim (e.rangeRestrict x) (0 : W)))
  refine compress M hc hir hs hm pulse W.subtype e.rangeRestrict ne he ?_
  intro T hT hne
  let a := sandwich W.subtype e.rangeRestrict T
  have ane : a ≠ 0 := by
    intro h
    refine hne (LinearMap.ext fun y => ?_)
    obtain ⟨x, rfl⟩ := e.surjective_rangeRestrict y
    exact Subtype.ext (DFunLike.congr_fun h x)
  have sub : LinearMap.range a ≤ W := by
    rintro _ ⟨x, rfl⟩
    exact (T (e.rangeRestrict x)).property
  have eq := Submodule.eq_of_le_of_finrank_le sub (le_of_not_gt (min a ⟨hT, ane⟩))
  intro y
  obtain ⟨x, hx⟩ := eq.ge y.property
  exact ⟨e.rangeRestrict x, Subtype.ext hx⟩

end OAI.NumberTheory.Langlands.LAG
