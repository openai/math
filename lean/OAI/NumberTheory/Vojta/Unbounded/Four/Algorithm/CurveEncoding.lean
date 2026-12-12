module

public import OAI.NumberTheory.Transcendence.Effective.AlgebraicCodeSpecification
public import OAI.NumberTheory.Transcendence.Eff.GaloisSpec
public import OAI.NumberTheory.Vojta.Unbounded.Four.Algorithm.Computability
public import OAI.NumberTheory.Vojta.Unbounded.Four.AlgebraicClosure
import OAI.NumberTheory.Transcendence.Eff.External
import OAI.NumberTheory.Transcendence.Effective.StandardCode

/-!
# Encoding the exceptional locus

Given a decision procedure checking whether a finite list exhausts
the exceptional curves, we can enumerate in search of a complete
list (no height bound is needed) and encode the output.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.Algorithm

open MvPolynomial OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective

public scoped instance : ERep K := .via toQbar

@[local effect] public lemma eff_to : Eff (fun x => toQbar x) := by
  eff_intro (x, h)
  eff_apply h

@[local effect] public lemma eff_from : Eff (fun x => toQbar.symm x) := by
  eff_intro x
  eff_rep
  rw [AlgEquiv.apply_symm_apply]
  eff

variable [EnumQbar]

@[local effect] public lemma enumerate_K : Can (enumField K) := by
  eff_split
  · repeat' eff_split
    all_goals
      repeat eff_intro _
      eff_rep
      simp
      eff
  eff_split
  · eff_intro x y
    rw [← toQbar.injective.eq_iff]
    eff
  eff_enum toQbar.symm
  · exact toQbar.symm.surjective
  · eff
  · eff

/-! ## Typed output predicates -/

local notation "PQ" => MvPolynomial (Fin 2) ℚ
local notation "PK" => MvPolynomial (Fin 2) K

private abbrev readK := toQbar.symm ∘ decodeComplex

private def valid (z : ComplexCode) : Prop :=
  (∀ y, z.1.describes y ↔ y = (decodeAlg z.1 : ℝ)) ∧
  (∀ y, z.2.describes y ↔ y = (decodeAlg z.2 : ℝ))

omit [EnumQbar] in
private lemma encode_complex (norm : AlgNormalization) :
    Can (INPUT x : K, FIND z, readK z = x ∧ valid z) := by
  obtain ⟨f, cf, hf⟩ := norm.normalize
  have : Eff f := eff_iff_computable.mpr cf
  eff_intro (x, a)
  eff_obtain z hz := a
  eff_use (f z.1, f z.2)
  · eff
  constructor
  · apply toQbar.injective
    simp only [readK, Function.comp_apply, AlgEquiv.apply_symm_apply, decodeComplex,
      (hf _).1]
    exact Subtype.ext hz
  · simp [valid, (hf _).1, (hf _).2]

omit [EnumQbar] in
private lemma encode_list (norm : AlgNormalization) :
    Can (INPUT ps : List PK, FIND ls : List (PolyCode ComplexCode),
      ls.map (decodePoly readK 2) = ps ∧
      ∀ l ∈ ls, ∀ t ∈ l, valid t.2 ∧ ∀ i ∈ t.1, i < 2) := by
  eff_intro ps
  let R (p : PK) (l : PolyCode ComplexCode) :=
    decodePoly readK 2 l = p ∧ ∀ t ∈ l, valid t.2 ∧ ∀ i ∈ t.1, i < 2
  eff_obtain ls h := can_list_choose PK (PolyCode ComplexCode) R ps
  · eff
  · eff_intro p _
    eff_apply can_encodePoly_good _ _ readK valid
    · eff_apply (encode_complex norm)
    · eff
  eff_use ls
  · eff
  constructor
  · symm
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_right_iff]
    exact h.imp (fun _ _ r => r.1.symm)
  · intro l hl
    obtain ⟨p, _, hp⟩ := (match_of_forall₂ h).2 l hl
    exact hp.2

/-! ## Search -/

@[expose] public def Exhausts (bad : ℝ → Set PK) (c : ℚ) (ps : List PK) : Prop :=
  ∀ p, p ∈ ps ↔ p ∈ bad c

private abbrev Accept (bad : ℝ → Set PK) (c : ℚ) (pair : PQ × List PK) : Prop :=
  map (algebraMap ℚ K) pair.1 = pair.2.prod ∧ Exhausts bad c pair.2 ∧ pair.2.Nodup

variable (bad : ℝ → Set PK)
variable (fin : ∀ c, 1 < c → (bad c).Finite)
variable (rat : ∀ c, 1 < c → ∃ q : PQ, map (algebraMap ℚ K) q = ∏ᶠ p ∈ bad c, p)

include fin rat

omit [EnumQbar] in
private lemma exists_pair (c : ℚ) (hc : 1 < c) : ∃ pair, Accept bad c pair := by
  have h : 1 < (c : ℝ) := by exact_mod_cast hc
  obtain ⟨q, hq⟩ := rat c h
  let s := (fin c h).toFinset
  refine ⟨(q, s.toList), ?_, ?_, s.nodup_toList⟩
  · rw [hq, finprod_mem_eq_finite_toFinset_prod _ (fin c h)]
    exact (Finset.prod_toList s).symm
  · intro p
    exact Finset.mem_toList.trans (Set.Finite.mem_toFinset _)

private abbrev Output := PolyCode RatCode × List (PolyCode ComplexCode)

private def Good (bad : ℝ → Set PK) (c : RatCode) (out : Output) : Prop :=
  1 < decodeRat c →
  let q := decodePoly decodeRat 2 out.1
  let ps := out.2.map (decodePoly readK 2)
  map (algebraMap ℚ K) q = ps.prod ∧ Exhausts bad (decodeRat c) ps ∧ ps.Nodup ∧
  (∀ t ∈ out.1, ∀ i ∈ t.1, i < 2) ∧
  (∀ l ∈ out.2, ∀ t ∈ l, valid t.2 ∧ ∀ i ∈ t.1, i < 2)

/-- A checker need not address invalid-input cases. -/
public theorem canCompute_of_check (norm : AlgNormalization)
    (check : Can (INPUT c : ℚ, ALL _ : 1 < c, INPUT ps, getE (Exhausts bad c ps))) :
    CanCompute toQbar bad := by
  apply (can_iff_computable (Spec := Good bad)).mp
  eff_intro c
  eff_cases hc : 1 < decodeRat c
  · eff
  · eff_obtain pair h : FIND pair, Accept bad (decodeRat c) pair
    · eff_search
      · exact exists_pair bad fin rat _ hc
      · eff
      · eff_intro pair
        eff_apply can_semi_of_decide
        eff_have := check (decodeRat c) hc pair.2
        · eff
        · eff
        unfold Accept
        eff
    eff_obtain q hq := can_encodePoly_good RatCode ℚ decodeRat (fun _ => True) 2 pair.1
    · eff_intro r
      eff_use encodeRat r
      · eff
      · exact ⟨decodeRat_encodeRat r, trivial⟩
    · eff
    eff_obtain ls hls := (encode_list norm) pair.2
    · eff
    eff_use (q, ls)
    · eff
    intro _
    dsimp only
    rw [hq.1, hls.1]
    exact ⟨h.1, h.2.1, h.2.2, fun t ht => (hq.2 t ht).2, hls.2⟩
  · eff_use ([], [])
    · eff
    · intro h
      exact (hc h).elim

end OAI.NumberTheory.Vojta.Unbounded.Four.Algorithm
