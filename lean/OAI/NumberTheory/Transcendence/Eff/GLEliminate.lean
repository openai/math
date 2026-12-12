module

public import OAI.NumberTheory.Transcendence.Groups.Group.Equations
public import OAI.NumberTheory.Transcendence.Eff.EliminateSpec
public import OAI.NumberTheory.Transcendence.Eff.MatrixESA
public import OAI.NumberTheory.Transcendence.Eff.Exact
public import OAI.NumberTheory.Transcendence.Eff.Galois
public import OAI.NumberTheory.Transcendence.Eff.MvPolynomial

/-! # Computing vanishing ideals for effective Zariski closed sets

Given effective semialgebraic data representing a Zariski
closed subset of affine space over qbar, compute generators
for vanishing ideal over coefficient field.
Also in GL.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Matrix MvPolynomial Groups

/-- A generating list suffices to cut the Zariski closure over K. -/
theorem vanIdeal_gens_iff {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι]
    {s : Set (ι → ℂ)} {ps : List (MvPolynomial ι K)}
    (hp : Ideal.span {p | p ∈ ps} = vanIdeal K s) (x : ι → ℂ) :
    x ∈ zClosureOver K s ↔ ∀ p ∈ ps, aeval x p = 0 := by
  rw [zInducing_id.mem_zClosureOver_iff_polynomial equivariantOver_id]
  simp only [id_eq, ← mem_vanIdeal]
  change vanIdeal K s ≤ RingHom.ker (aeval x) ↔ _
  rw [← hp, Ideal.span_le]
  rfl

theorem exists_van_cut {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι]
    {s : Set (ι → ℂ)} (hc : ZClosed s) (hd : DefinedOver K s) :
    ∃ ps : List (MvPolynomial ι K), s = {x | ∀ p ∈ ps, aeval x p = 0} := by
  obtain ⟨t, ht⟩ := (vanIdeal K s).fg_of_isNoetherianRing
  exact ⟨t.toList, Set.ext fun x => by
    rw [Set.mem_ofPred, ← vanIdeal_gens_iff (s := s), hc.zClosureOver_eq hd]
    simpa using ht⟩

theorem can_vanGens_of_esa [ESATheory] [Eliminate] :
    Can (ALL K, ALL (ι : Type) [Fintype ι] [ERep ι]
        (s : Set (ι → ℂ)) (_ : ZClosed s) (_ : DefinedOver qbar s),
      coeffData K ⟶ₑ finData ι ⟶ₑ esa (· ∈ s) ⟶ₑ vanGens K s) := by
  eff_intro K ι _ _ s hc hd _ _ _
  eff_obtain ps hp : FIND ps : List (MvPolynomial ι qbar),
    s = {x | ∀ p ∈ ps, aeval x p = 0}
  · eff_search
    · exact exists_van_cut hc hd
    · eff
    · eff_intro ps
      rw [Set.ext_iff]
      simp only [Set.mem_ofPred_eq]
      eff_apply can_semi_of_decide
      eff_apply esa.decide
      esa_eff
  rw [← Set.image_id (s := s), hp]
  eff_apply Eliminate.can K ι ι ps id <;> eff

/-! ### General linear group -/

local macro "INDEX " ι:ident ", " t:term : term =>
  `(ALL ($ι:ident : Type) [Fintype $ι] [DecidableEq $ι] [ERep $ι],
      finData $ι ⟶ₑ $t)

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Generating list of GL relations. -/
def glGens (R : Type) [CommRing R] [Algebra R ℂ] [ERep R] [ERep n]
    (s : Set (GL n ℂ)) : ETask :=
  FIND ps : List (MvPolynomial (Bool × n × n) R),
    Ideal.span {p | p ∈ ps} = GLRelations R s

@[effect]
theorem esa.glEntries [ESABase] :
    Can (ECODE X R, INDEX n, ALL [CommRing R],
      SAINPUT f : X → GL n R, esa (fun x => glEntries (f x))) := by
  eff_intro' X R n f
  eff_apply esa.pi
  eff_intro v
  eff_cases h : v.1 = true
  · eff
  · esa_via fun x => (f x).inv v.2.1 v.2.2
    · esa_eff
    · rcases v with ⟨(_ | _),i,j⟩
      · cases h
      · rfl
  · esa_via fun x => (f x).val v.2.1 v.2.2
    · esa_eff
    · rcases v with ⟨(_ | _),i,j⟩
      · rfl
      · exact (h rfl).elim

theorem glGens_eq_vanGens (K : IntermediateField ℚ ℂ) [ERep n] (s : Set (GL n ℂ)) :
    glGens K s = vanGens K (glEntries '' s) := by
  have e : GLRelations K s = vanIdeal K (glEntries '' s) :=
    Ideal.ext fun p => by rw [mem_GLRelations, mem_vanIdeal, Set.forall_mem_image]
  rw [glGens, e, ← vanGens]

theorem can_glGens_of_esa [ESATheory] [Eliminate] :
    Can (INDEX n, ALL K, ALL (s : Set (GL n ℂ)) (_ : ZClosed s) (_ : DefinedOver qbar s),
      coeffData K ⟶ₑ esa (· ∈ s) ⟶ₑ glGens K s) := by
  eff_intro n _ _ _ _ K s hc hd _ _
  rw [glGens_eq_vanGens]
  eff_apply can_vanGens_of_esa K _ _ (zInducing_glEntries.zClosed_image hc)
    (hd.image equivariantOver_glEntries)
  · eff
  · eff
  · simp only [Set.mem_image]
    esa_eff

theorem glGens_cut_iff {R : Type} [Field R] [Algebra R ℂ] {s : Set (GL n ℂ)}
    {ps : List (MvPolynomial (Bool × n × n) R)}
    (hp : Ideal.span {p | p ∈ ps} = GLRelations R s) (x : GL n ℂ) :
    x ∈ zClosureOver R s ↔ ∀ p ∈ ps, aeval (glEntries x) p = 0 := by
  rw [mem_zClosureOver_iff_GLRelations]
  change GLRelations R s ≤ RingHom.ker (aeval (glEntries x)) ↔ _
  rw [← hp, Ideal.span_le]
  rfl

theorem can_esa_of_glGens [ESABase] :
    Can (INDEX n, ALL (K : IntermediateField ℚ ℂ) (s : Set (GL n ℂ)),
      glGens K s ⟶ₑ esa (· ∈ zClosureOver K s)) := by
  eff_intro n _ _ _ _ K s h
  eff_obtain ps hp := h
  simp only [glGens_cut_iff hp]
  esa_eff

theorem can_esa_of_glGens_rat [ESABase] :
    Can (INDEX n, ALL s : Set (GL n ℂ),
      glGens ℚ s ⟶ₑ esa (· ∈ zClosureOver ℚ s)) := by
  eff_intro n _ _ _ _ s h
  eff_obtain ps hp := h
  simp only [glGens_cut_iff hp]
  esa_eff

theorem can_glGens_rat_of_esa [ESATheory] [Eliminate] :
    Can (INDEX n, ALL (s : Set (GL n ℂ)) (_ : ZClosed s) (_ : DefinedOver qbar s),
      esa (· ∈ s) ⟶ₑ glGens ℚ s) := by
  eff_intro n _ _ _ _ s hc hd _
  let B : IntermediateField ℚ ℂ := ⊥
  eff_obtain ps hp : glGens B s
  · unfold B
    eff_apply can_glGens_of_esa n _ s hc hd <;> eff
  let f := MvPolynomial.map (σ := Bool × n × n) (algebraMap ℚ B)
  have hf : Function.Surjective f := MvPolynomial.map_surjective _ <| by
    rw [Subsingleton.elim (algebraMap ℚ B)
      ((IntermediateField.botEquiv ℚ ℂ).symm.toAlgHom.toRingHom)]
    exact (IntermediateField.botEquiv ℚ ℂ).symm.surjective
  eff_obtain qs hq : FIND qs : List _, qs.map f = ps
  · eff_search
    · exact hf.list_map _
    · eff
    · unfold f; eff
  eff_use qs
  · eff
  have h : (Ideal.span {q | q ∈ qs}).map f = GLRelations B s := by
    rw [Ideal.map_span, ← hp, ← hq]
    congr 1; ext; simp
  have hk : RingHom.ker f = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp
    (MvPolynomial.map_injective _ (algebraMap ℚ B).injective)
  rw [← comap_GLRelations ℚ B s, ← h, Ideal.comap_map_of_surjective' f hf, hk, sup_bot_eq]

end OAI.NumberTheory.Transcendence.Effective
