module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecTasks
public import OAI.NumberTheory.Transcendence.Eff.External
public import OAI.NumberTheory.Transcendence.Eff.NumberFieldDefs

/-!
# Polynomial and number field codecs; more Label API
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.Codec

@[effect] lemma codec_alg : Can (ALL z, codec (.alg z) (exactC z)) := by
  unfold Format.alg exactC
  eff

@[effect] lemma codec_coeff :
    Can (ALL (K : IntermediateField ℚ ℂ) (z : K), codec (.coeff z) (getE z)) := by
  eff_intro K z
  eff_apply codec_alg

@[effect] lemma codec_field : Can (ALL K, codec (.field K) (nfData K)) := by
  unfold Format.field nfData genField
  eff

@[effect] lemma codec_rat : Can (ALL x, codec (.rat x) (getE x)) := by
  unfold Format.rat
  eff_intro x
  eff_apply codec_trans (FIND z, decodeRat z = x)
  · eff
  · eff_intro h
    eff_obtain z hz := h
    rw [← hz]
    eff
  · eff_intro _
    eff_use encodeRat x
    · eff
    · simp

section Poly
open MvPolynomial

def termsEval {ι R : Type*} [CommSemiring R] (ts : List (List ι × R)) : MvPolynomial ι R :=
  (ts.map fun t => C t.2 * (t.1.map X).prod).sum

lemma termsEval_mul_X {ι R : Type*} [CommSemiring R] (ts : List (List ι × R)) (i : ι) :
    termsEval (ts.map fun t => (i :: t.1, t.2)) = termsEval ts * X i := by
  unfold termsEval
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [ih, add_mul, mul_assoc, mul_comm (X i)]

lemma can_terms :
    Can (ALL (ι R : Type*) [CommSemiring R] [ERep ι] [ERep R],
      INPUT p : MvPolynomial ι R, FIND ts, termsEval ts = p) := by
  eff_intro ι R _ _ _
  eff_apply Mv.can_induction R ι _
  · eff_use []
    · eff
    · simp [termsEval]
  · eff_intro r
    eff_use [([], r)]
    · eff
    · simp [termsEval]
  · eff_intro p q h k
    eff_obtain ts ht := h
    eff_obtain us hu := k
    eff_use ts ++ us
    · eff
    · rw [← ht, ← hu]; simp [termsEval]
  · eff_intro p i h
    eff_obtain ts ht := h
    eff_use ts.map fun t => (i :: t.1, t.2)
    · eff
    · rw [termsEval_mul_X, ht]

@[effect] lemma codec_poly :
    Can (ALL (ι R : Type*) [CommSemiring R] [ERep ι] [ERep R] (cf : R → Format),
      semiringOps R ⟶ₑ (ALL x, codec (cf x) (getE x)) ⟶ₑ
        INPUT l : Label ι, ALL p, codec (.poly l cf p) (getE p)) := by
  eff_intro ι R _ _ _ cf _ _ l p
  eff_apply codec_trans (FIND ts, termsEval ts = p)
  · unfold Format.poly termsEval
    eff
  · eff_intro h
    eff_obtain ts ht := h
    rw [← ht]
    unfold termsEval
    eff
  · eff_intro _
    eff_apply can_terms
    eff

end Poly

namespace Label

lemma exists_label (ι : Type*) [Finite ι] : Nonempty (Label ι) := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨⟨_,e⟩⟩

/-- Canonical representation attached to numbering. -/
@[implicit_reducible] def rep {ι : Type*} (l : Label ι) : ERep ι := .via l.equiv

lemma can_from_size : Can (ALL (ι : Type*) (l : Label ι), letI := l.rep
    getE l.n ⟶ₑ getE l) := by
  eff_intro ι l _
  let := l.rep
  eff_change getE l.n ∧ₑ getE l.equiv
  eff_split
  · eff
  eff_change getE ⇑l.equiv ∧ₑ getE ⇑l.equiv.symm
  eff_split
  · eff_intro (_,h)
    eff_apply h
  · eff_intro i
    eff_change getE (l.equiv (l.equiv.symm i))
    simp only [Equiv.apply_symm_apply]
    eff

@[effect] lemma can_mk :
    Can (ALL (ι : Type*) [ERep ι], INPUT n e, getE (Label.mk n e : Label ι)) := by
  eff_intro ι _ n e
  eff_change getE n ∧ₑ getE e
  eff

@[effect] lemma eff_unit : Eff Label.unit := by
  have h : Eff (Equiv.ofUnique Unit (Fin 1)) := by
    eff_apply can_equiv_of_coe
    · eff
    · eff
    · eff_intro i
      eff_via (0 : Fin 1)
      · eff
      · exact Subsingleton.elim ..
  unfold Label.unit
  eff

@[effect] lemma eff_bool : Eff Label.bool := by
  have h : Eff finTwoEquiv.symm := by
    eff_apply can_equiv_of_coe
    · eff
    · eff
    · eff_intro b
      eff_via if b then (1 : Fin 2) else 0
      · eff
      · cases b <;> rfl
  unfold Label.bool
  eff

-- tiny analogue of MumfordTate.KZ.DisplayEff.finSumEff without dependency
lemma eff_sum_equiv : Eff (@finSumFinEquiv) := by
  eff_intro m n
  eff_apply can_equiv_of_coe
  · eff
  · eff
  · eff_intro x
    eff_change getE (Sum.elim (Fin.castAdd n) (Fin.natAdd m) x)
    eff

lemma eff_prod_equiv : Eff (@finProdFinEquiv) := by
  eff_intro m n
  eff_apply can_equiv_of_coe
  · eff
  · eff
  · eff_intro x
    eff_change getE (x.2.val + n * x.1.val)
    eff

@[effect] lemma can_sum :
    Can (ALL (ι σ : Type*) [ERep ι] [ERep σ],
      INPUT (l : Label ι) (m : Label σ), getE (l.sum m)) := by
  unfold sum
  eff [eff_sum_equiv]

@[effect] lemma can_prod :
    Can (ALL (ι σ : Type*) [ERep ι] [ERep σ],
      INPUT (l : Label ι) (m : Label σ), getE (l.prod m)) := by
  unfold prod
  eff [eff_prod_equiv]

@[effect] lemma can_sigma :
    Can (ALL (ι σ : Type*) [ERep ι] [ERep σ],
      INPUT (l : Label ι) (m : Label σ), getE (l.sigma m)) := by
  unfold sigma Equiv.sigmaEquivProd
  eff

end Label

end OAI.NumberTheory.Transcendence.Effective.Codec
