module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample

/-!
# Ampleness and properness

On a scheme proper over an affine, the nonvanishing locus of any section
of an ample line bundle is affine, and a basepoint-free finite system of
sections defines a finite morphism to relative projective space.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits

variable {X Y S : Scheme.{0}}

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {L : X.Line}

private theorem finite_aux (g : X ⟶ Y) [IsProper g]
    (h : ∀ x : X, ∃ U : Y.Opens,
      g x ∈ U ∧ IsAffineOpen U ∧ IsAffineOpen (g ⁻¹ᵁ U)) :
    IsFinite g := by
  refine IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance,
    isAffineHom_of_forall_exists_isAffineOpen g fun y => ?_⟩
  by_cases hy : y ∈ Set.range g
  · obtain ⟨x, rfl⟩ := hy
    exact h x
  let W : Y.Opens := ⟨_, g.isClosedMap.isClosed_range.isOpen_compl⟩
  obtain ⟨U, hu, hy, hi⟩ := exists_isAffineOpen_mem_and_subset (U := W) hy
  have hp : g ⁻¹ᵁ U = ⊥ := bot_unique fun x hx => (hi hx ⟨x, rfl⟩).elim
  exact ⟨U, hy, hu, by rw [hp]; exact isAffineOpen_bot X⟩

variable {ι : Type} [Finite ι] (f : X ⟶ S) [IsProper f] [IsAffine S]

omit [Finite ι] [IsProper f] [IsAffine S] in
theorem Generates.preimage_relChart {s : ι → X.Raw} (h : L.Generates s) (i : ι) :
    prod.lift f h.hom ⁻¹ᵁ PSpace.relChart S i = X.unitOpen (s i) := by
  change (prod.lift f h.hom ≫ prod.snd) ⁻¹ᵁ PSpace.chart i = _
  rw [prod.lift_snd, h.preimage_chart]

private theorem gen_finite {s : ι → X.Raw} (h : L.Generates s)
    (ha : ∀ x : X, ∃ i, x ∈ X.unitOpen (s i) ∧ IsAffineOpen (X.unitOpen (s i))) :
    IsFinite (prod.lift f h.hom) := by
  have : IsProper (prod.lift f h.hom) :=
    (IsProper.comp_iff (g := prod.fst)).mp (by rw [prod.lift_fst]; infer_instance)
  apply finite_aux
  intro x
  obtain ⟨i, hx, hi⟩ := ha x
  rw [← h.preimage_relChart f] at hx hi
  exact ⟨_, hx, PSpace.isAffineOpen_relChart S i, hi⟩

include f in
theorem IsAmple.isAffineOpen (h : L.IsAmple) {s : X.Raw} (hs : L.Reg s) :
    IsAffineOpen (X.unitOpen s) := by
  obtain ⟨n, hn, σ, _, t, ht, ha⟩ := h.exists_generates
  let v : Option σ → X.Raw := fun i => i.elim (s ^ n) t
  have g : (L ^ n).Generates v := by
    constructor
    · rintro (_ | i)
      · exact hs.pow n
      · exact ht.reg i
    · intro x
      obtain ⟨i, hi⟩ := ht.exists_isUnit x
      exact ⟨some i, hi⟩
  have := gen_finite f g (fun x =>
    let ⟨i, hi⟩ := ht.exists_mem_unitOpen x
    ⟨some i, hi, ha i⟩)
  rw [← X.unitOpen_pow s hn.ne']
  change IsAffineOpen (X.unitOpen (v none))
  rw [← g.preimage_relChart f]
  exact (PSpace.isAffineOpen_relChart ..).preimage _

theorem Generates.isFinite {s : ι → X.Raw} (h : L.Generates s) (ha : L.IsAmple) :
    IsFinite (prod.lift f h.hom) :=
  gen_finite f h fun x =>
    let ⟨i, hi⟩ := h.exists_mem_unitOpen x
    ⟨i, hi, ha.isAffineOpen f (h.reg i)⟩

end OAI.NumberTheory.Transcendence.LineBundle
