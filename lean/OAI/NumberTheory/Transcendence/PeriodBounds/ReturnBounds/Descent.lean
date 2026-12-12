module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.EtaleLemmas
import OAI.NumberTheory.Transcendence.Groups.Affine.Null
import OAI.NumberTheory.Transcendence.Curves.Cover.BaseChange

/-!
# Cost of the geometric component

Over a number field, through a given point of a smooth affine,
obtain a geometric component over a larger field. If the variety
is étale over a smooth geometrically integral base and
has generic rank at most d over it, we need an extension
of degree at most d.

This builds on the proof of the return bounds.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open scoped TensorProduct

variable {E F : Type} [Field E] [Field F]

/-- If a finite extension embeds over E into an étale R-algebra,
and R is geometrically integral, then the rank pays for the degree. -/
lemma Geometric.cost {R C : Type} [CommRing R] [CommRing C]
    [Algebra E R] [Algebra E C] [Algebra R C] [IsScalarTower E R C]
    [Algebra.Etale R C] [Nontrivial C]
    [CharZero E] [Algebra E F] [FiniteDimensional E F]
    (hr : Geometric E R) (f : F →ₐ[E] C) :
    (Module.finrank E F : Cardinal) ≤ Module.rank R C := by
  have := hr.domain
  have := hr F
  have : Algebra.Etale E F := Curves.Cover.finite_etale_extension
  let g := Algebra.TensorProduct.lift (Algebra.ofId R C) f (fun _ _ => .all ..)
  rw [← finrank_finite_flat E R F, Module.finrank_eq_rank]
  exact g.toLinearMap.rank_le_of_injective (etale_injective (etale_cancel g))

variable [CharZero F]

-- Generalizations across Descent+Through, adapted from
-- ReturnBounds.Through (scalar_of_integral / hom_of_point).
lemma Geometric.scalar {B : Type} [CommRing B] [Algebra E B]
    (h : Geometric E B) {x : B} (hx : IsIntegral E x) :
    ∃ c, algebraMap E B c = x := by
  have := h.domain
  let L := integralClosure E B
  have : IsField L := isField_of_isIntegral_of_isField' (Field.toIsField E)
  let := this.toField
  obtain ⟨c,hc⟩ := Geometric.no_field h L.val ⟨x,hx⟩
  exact ⟨c,congrArg Subtype.val hc⟩

lemma Geometric.includes
    {M L : IntermediateField ℚ F} [FiniteDimensional ℚ L]
    {B : Type} [CommRing B] [Algebra M B] (h : Geometric M B)
    (y : B →+* F) (hy : ∀ c : M, y (algebraMap M B c) = c)
    (f : L →+* B) (e : ∀ c : L, y (f c) = c) :
    ∃ u : L ≤ M, ∀ c, f c = algebraMap M B (IntermediateField.inclusion u c) := by
  let := Algebra.compHom B (algebraMap ℚ M)
  choose d hd using fun c =>
    h.scalar (((IsIntegral.map f.toRatAlgHom) (IsIntegral.of_finite ℚ c)).tower_top)
  have val c : (d c : F) = (c : F) :=
    (hy _).symm.trans ((congrArg y (hd c)).trans (e c))
  have le : L ≤ M := fun z hz => Set.mem_of_eq_of_mem (val ⟨z,hz⟩).symm (d _).property
  exact ⟨le, fun c => (hd c).symm.trans (congrArg _ (Subtype.ext (val c)))⟩

theorem point_factor
    {E : IntermediateField ℚ F} [FiniteDimensional ℚ E]
    {R : Type} [CommRing R] [Algebra E R] [Algebra.Smooth E R]
    {A : Type} [CommRing A] [Algebra E A] [Algebra R A] [IsScalarTower E R A]
    [Algebra.Etale R A] {d : ℕ}
    (hr : Geometric E R) (hd : Module.rank R A ≤ d)
    (x : A →ₐ[E] F) :
    ∃ (L : IntermediateField ℚ F) (h : E ≤ L),
      letI := (IntermediateField.inclusion h).toAlgebra
      FiniteDimensional ℚ L ∧
      Module.finrank ℚ L ≤ Module.finrank ℚ E * d ∧
      (∀ (M : IntermediateField ℚ F) (B : Type) [CommRing B] [Algebra M B] [Algebra E B],
        Geometric M B → ∀ (t : A →ₐ[E] B) (v : B →ₐ[M] F),
          (∀ a, v (t a) = x a) → L ≤ M) ∧
      ∃ (C : Type) (_ : CommRing C) (_ : Algebra L C)
        (q : L ⊗[E] A →ₐ[L] C) (y : C →ₐ[L] F),
        Algebra.Smooth L C ∧ Geometric L C ∧
        Clopen q.toRingHom ∧
        ∀ a, y (q (1 ⊗ₜ[E] a)) = x a := by
  let := x.toAlgebra
  have : Algebra.Smooth E A := .comp E R A
  obtain ⟨C, _, _, _, summand, _, ⟨p⟩⟩ :=
    Rocks.of_prerequisites.summand (E := E) (A := A) (B := F)
  let := Algebra.compHom C (algebraMap R A)
  let := Algebra.compHom C (algebraMap E A)
  have : IsScalarTower E A F := .of_algebraMap_eq fun _ => (x.commutes _).symm
  have : IsScalarTower R A C := .of_algebraMap_eq' rfl
  have : IsScalarTower E A C := .of_algebraMap_eq' rfl
  have : IsScalarTower E R C := .of_algebraMap_eq fun a =>
    congrArg (algebraMap A C) (IsScalarTower.algebraMap_apply E R A a)
  have : Algebra.Etale R C := .comp R A C
  have : Algebra.Smooth E C := .comp E A C
  obtain ⟨L, h, _, fd, sm, geo, tower, py⟩ := Geometric.polish (p.restrictScalars E)
  let := (IntermediateField.inclusion h).toAlgebra
  have : FiniteDimensional E L := .of_restrictScalars_finite ℚ E L
  have : IsScalarTower E L C := .of_algebraMap_eq tower
  refine ⟨L, h, fd, ?_, ?_, ?_⟩
  · rw [← Module.finrank_mul_finrank ℚ E L]
    apply Nat.mul_le_mul_left
    rw [← Nat.cast_le (α := Cardinal)]
    exact (hr.cost (IsScalarTower.toAlgHom E L C)).trans
      (((IsScalarTower.toAlgHom R A C).toLinearMap.rank_le_of_surjective summand.surj).trans hd)
  · -- through the connected summand
    intro M B _ _ _ g t v tv
    have := g.domain
    let i := IsScalarTower.toAlgHom E A C
    have ci : Clopen i.toRingHom := summand
    obtain ⟨j, rfl⟩ := ci.factor
      (fun _ => IsIdempotentElem.iff_eq_zero_or_one.mp) t p.toRingHom v.toRingHom
      (fun a => (p.commutes a).trans (tv a).symm)
    suffices pts : ∀ c : L, v (j (algebraMap L C c)) = c by
      obtain ⟨w, -⟩ := g.includes v.toRingHom v.commutes
        (j.toRingHom.comp (algebraMap L C)) pts
      exact w
    intro c
    rw [← py]
    obtain ⟨a, ea⟩ := ci.surj (algebraMap L C c)
    rw [← ea]
    exact (tv a).trans (p.commutes a).symm
  · obtain ⟨q, hq⟩ := (AlgHom.liftEquiv E L A C).symm.surjective
      (IsScalarTower.toAlgHom E A C)
    have hqa (a) : q (1 ⊗ₜ a) = algebraMap A C a := DFunLike.congr_fun hq _
    let y : C →ₐ[L] F := { p with commutes' := py }
    have : Algebra.Etale E L := Curves.Cover.finite_etale_extension
    refine ⟨C, _, _, q, y, sm, geo, .cancel ?_ (etale_right E L A), fun a => ?_⟩
    · rw [show q.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom =
            algebraMap A C from RingHom.ext hqa]
      exact summand
    · rw [hqa]
      exact p.commutes a

variable {ι σ : Type} [Fintype ι] [Finite σ] {idx : σ → ι} {e : Equations idx}

/-- Package a face as a facet, up to isomorphism. -/
lemma Equations.Face.facet {A : Type} [CommRing A] [Algebra E A] {a : ι → A}
    (ha : e.Face E a) :
    ∃ (Z : Facet e E) (f : Z.A ≃ₐ[E] A), f ∘ Z.b = a := by
  obtain ⟨_, sm, dom, ⟨_, _, par, _, _, pos, le⟩, -⟩ := ha.facts
  exact ⟨⟨_, _, ha.solves, ha, par, pos, le⟩, .refl, rfl⟩

/-- Through a given solution over F, find a skin at bounded cost. -/
theorem Equations.Solves.skin (L : IntermediateField ℚ F) [FiniteDimensional ℚ L]
    {x : σ → F} {b : ι → F} (hb : e.Solves x b) :
    ∃ (s : Skin F e) (z : s.Z.A →ₐ[s.E] F),
      L ≤ s.E ∧ Module.finrank ℚ s.E ≤ Module.finrank ℚ L * e.degree ∧
      z ∘ s.Z.b = b ∧
      ∀ (M : IntermediateField ℚ F), L ≤ M →
        ∀ (B : Type) [CommRing B] [Algebra M B] (a : ι → B), e.Face M a →
          ∀ y : B →ₐ[M] F, y ∘ a = b → s.E ≤ M := by
  obtain rfl := hb.coord
  have := hb.good.domain L
  have := e.smooth_U L
  obtain ⟨R, _, _, a, _, ha, _, _, _, _, _, rk⟩ := e.exists_total L
  obtain ⟨p, hp⟩ := (ha.universal b hb).exists
  obtain ⟨E, h, h'⟩ := point_factor (d := e.degree) (hb.good.geometric L)
    (by rw [← Module.finrank_eq_rank, rk]) p
  let := (IntermediateField.inclusion h).toAlgebra
  obtain ⟨_, le, least, C, _, _, q, y, _, geo, hq, hy⟩ := h'
  have hf : e.Face E (fun i => q (1 ⊗ₜ a i)) :=
    ⟨geo, _, _, _, _, ha.baseChange E, q, rfl, hq⟩
  obtain ⟨Z, f, hf⟩ := hf.facet
  refine ⟨⟨E, Z⟩, y.comp f.toAlgHom, h, le, ?_, ?_⟩
  · change y ∘ (f ∘ Z.b) = _
    rw [hf, ← hp]
    exact funext fun i => hy _
  · intro M lm B _ _ u hu v hv
    let := Algebra.compHom B (IntermediateField.inclusion lm).toRingHom
    obtain ⟨t, ht⟩ := (ha.universal u hu.solves).exists
    apply least M B hu.geometric t v
    let w : B →ₐ[L] F := { v with commutes' := fun _ => v.commutes _ }
    have tw : w.comp t = p := ha.ext (show v ∘ (t ∘ a) = p ∘ a by rw [ht, hv, hp])
    exact DFunLike.congr_fun tw

theorem DescendFace.of_prerequisites : DescendFace := by
  intro ι σ _ _ idx e L _ _ _ A _ _ a ha
  have := ha.domain
  have := ha.facts.smooth
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  obtain ⟨x, -⟩ := Groups.exists_algHom_ker L L hm
  obtain ⟨s, y, _, le, hy, -⟩ := (ha.solves.map x.toRingHom).skin ⊥
  let f := Algebra.TensorProduct.lift (AlgHom.id L L) y (fun _ _ => .all ..)
  obtain ⟨g, hg⟩ := (s.Z.face.baseChange L).equiv ha f x (by
    funext i
    simpa [f] using congrFun hy i)
  exact ⟨s, g, by simpa using le, congrFun hg⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
