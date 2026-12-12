module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Packets.Spec
import OAI.NumberTheory.Transcendence.Arith.Place.Infinity
import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs

/-!
# Allotting slots

See ApproximationWitness.Spec. We actually distribute all places over each place
that has any packet occurrences, and recover at least a 1/(2r)
fraction in each packet, independently of the lifting degree.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.SlotDistribution
open NumberField
open Module hiding mk
open NumberField.InfinitePlace
open NumberField.ComplexEmbedding

variable {I : Type} {D E : IntermediateField ℚ ℂ}

private abbrev liftMap (h : D ≤ E) := (IntermediateField.inclusion h).toRingHom
local notation "res(" h ")" => liftMap h

lemma orient {v : D →+* ℂ} {w : InfinitePlace E}
    (h : D ≤ E) (e : w.comap res(h) = mk v) :
    ∃ τ, mk τ = w ∧ τ.comp res(h) = v := by
  rw [← w.mk_embedding, comap_mk, mk_eq_iff] at e
  rcases e with rfl | rfl
  · exact ⟨_, w.mk_embedding, rfl⟩
  · exact ⟨_, (mk_eq_iff.mpr (Or.inr rfl)).symm.trans w.mk_embedding, rfl⟩

lemma orient_unique [NumberField D] (imag : Complex.I ∈ D)
    {τ τ' : E →+* ℂ} (h : D ≤ E) (p : mk τ = mk τ')
    (q : τ.comp res(h) = τ'.comp res(h)) : τ = τ' := by
  let i : Arith.RootI D := ⟨⟨_, imag⟩, Subtype.ext Complex.I_sq⟩
  rcases mk_eq_iff.mp p with p | rfl
  · exact p
  · rw [conjugate_comp] at q
    exact (isComplex_mk_iff.mp (i.isComplex _) (ComplexEmbedding.isReal_iff.mpr q.symm)).elim

variable (P : I → Set (D →+* ℂ))

lemma occurs_bound [NumberField D] [Finite I] (v : InfinitePlace D) :
    occurrences P v ≤ 2 * Nat.card I := by
  classical
  refine le_trans (Nat.card_le_card_of_injective
    (β := {σ // mk σ = v} × I) (fun z => (⟨z.val.2, z.property.2⟩, z.val.1))
    (fun a b e => Subtype.ext (Prod.ext (congrArg Prod.snd e)
      (congrArg (fun z => z.1.val) e)))) ?_
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_subtype, v.card_filter_mk_eq]
  exact Nat.mul_le_mul_right _ (by unfold mult; split <;> decide)

lemma over [NumberField D] [NumberField E] (imag : Complex.I ∈ D) (h : D ≤ E)
    (v : InfinitePlace D) :
    letI := (IntermediateField.inclusion h).toAlgebra
    finrank D E ≤ Nat.card {w : InfinitePlace E // w.comap res(h) = v} := by
  let := (IntermediateField.inclusion h).toAlgebra
  rw [← Arith.Emb.card_fiber_comp v.embedding]
  refine Nat.card_le_card_of_injective (fun τ => ⟨mk τ.val, ?_⟩)
    (fun τ τ' e => Subtype.ext (orient_unique imag h (congrArg Subtype.val e)
      (τ.property.trans τ'.property.symm)))
  exact (comap_mk ..).trans ((congrArg mk τ.property).trans v.mk_embedding)

/-- Assign places to packet-occurrence slots (with copies indexed by k). -/
structure Tags (h : D ≤ E) (t : ℕ) where
  tag : InfinitePlace E → I → (D →+* ℂ) → Fin t → Prop
  compatible {w i σ k} : tag w i σ k → σ ∈ P i ∧ w.comap res(h) = mk σ
  unique {w i j σ σ' k l} : tag w i σ k → tag w j σ' l → i = j ∧ σ = σ' ∧ k = l
  hit {i σ} : σ ∈ P i → ∀ k, ∃ w, tag w i σ k
  full {w} : 0 < occurrences P (w.comap res(h)) → ∃ i σ k, tag w i σ k

lemma tags [NumberField D] [NumberField E] [Finite I] (h : D ≤ E) {t : ℕ}
    (pos : 0 < t)
    (enough : ∀ v, occurrences P v * t ≤ Nat.card {w : InfinitePlace E // w.comap res(h) = v}) :
    Nonempty (Tags P h t) := by
  let W (v : InfinitePlace D) := {w : InfinitePlace E // w.comap res(h) = v}
  let S (v : InfinitePlace D) :=
    {z : I × (D →+* ℂ) // z.2 ∈ P z.1 ∧ mk z.2 = v}
  have get (v) (p : 0 < Nat.card (S v)) :
      ∃ f : W v → S v × Fin t, Function.Surjective f := by
    have := (Nat.card_pos_iff.mp p).1
    have : Nonempty (Fin t) := ⟨⟨0, pos⟩⟩
    have few : Nat.card (S v × Fin t) ≤ Nat.card (W v) := by
      rw [Nat.card_prod, Nat.card_fin]
      exact enough _
    classical
    have := Fintype.ofFinite I
    simp only [Nat.card_eq_fintype_card] at few
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le few
    obtain ⟨g, hg⟩ := f.injective.hasLeftInverse
    exact ⟨g, fun x => ⟨_, hg x⟩⟩
  choose f onto using get
  let forget (v) (s : S v × Fin t) := (s.1.val, s.2)
  refine ⟨⟨fun w i σ k => ∃ v p h₀, forget v (f v p ⟨w, h₀⟩) = ((i, σ), k), ?_, ?_, ?_, ?_⟩⟩
  · rintro w i σ k ⟨v, p, h₀, e⟩
    simp only [forget, Prod.ext_iff] at e
    rw [← e.1.1, ← e.1.2, h₀]
    exact ⟨(f v p _).1.property.1, (f v p _).1.property.2.symm⟩
  · rintro w i j σ σ' k l ⟨_, p, rfl, e⟩ ⟨_, _, rfl, e'⟩
    rcases Prod.mk.inj (e.symm.trans e') with ⟨pair, rfl⟩
    exact ⟨(Prod.mk.inj pair).1, (Prod.mk.inj pair).2, rfl⟩
  · intro i σ hσ k
    let slot : S (mk σ) := ⟨(i, σ), hσ, rfl⟩
    have : Nonempty (S (mk σ)) := ⟨slot⟩
    obtain ⟨w, e⟩ := onto (mk σ) Nat.card_pos (slot, k)
    exact ⟨w.val, _, _, w.property, congrArg (forget _) e⟩
  · intro w p
    exact ⟨_, _, _, _, p, rfl, rfl⟩

lemma swap_home {h : D ≤ E} {t : ℕ} (pos : 0 < t)
    (T : Tags P h t) (home : Option I) :
    ∃ T' : Tags P h t, ∀ i ∈ home, D.val.toRingHom ∈ P i →
      ∃ k, T'.tag (mk E.val.toRingHom) i D.val.toRingHom k := by
  classical
  by_cases H : ∃ i ∈ home, D.val.toRingHom ∈ P i
  · obtain ⟨i, hi, mem⟩ := H
    obtain ⟨w, hw⟩ := T.hit mem ⟨0, pos⟩
    let x := mk E.val.toRingHom
    let good : x.comap res(h) = w.comap res(h) :=
      (comap_mk ..).trans (T.compatible hw).2.symm
    let e := Equiv.swap x w
    have agree (z) : (e z).comap res(h) = z.comap res(h) := by
      by_cases a : z = x
      · simpa [a, e] using good.symm
      by_cases b : z = w
      · simpa [b, e] using good
      · rw [Equiv.swap_apply_of_ne_of_ne a b]
    refine ⟨⟨fun z => T.tag (e z), ?_, fun a b => T.unique a b, ?_, ?_⟩, ?_⟩
    · intro z j σ k htag
      rw [← agree z]
      exact T.compatible htag
    · intro j σ hmem k
      obtain ⟨z, hz⟩ := T.hit hmem k
      exact ⟨e.symm z, by simpa⟩
    · intro z hpos
      exact T.full (by rwa [agree z])
    · intro j hj _
      have : j = i := Option.some.inj (hj.symm.trans hi)
      refine ⟨⟨0, pos⟩, ?_⟩
      change T.tag (e x) j _ _
      simpa [this, e] using hw
  · exact ⟨T, fun i hi mem => (H ⟨i, hi, mem⟩).elim⟩

lemma allot [NumberField D] [NumberField E] [Finite I] (h : D ≤ E) (imag : Complex.I ∈ D)
    (r : ℕ) (pos : 0 < r) (bound : ∀ v, occurrences P v ≤ r)
    (degree : finrank ℚ D * r ≤ finrank ℚ E) (home : Option I) :
    ∃ Q, Allotment r P h Q ∧
      ∀ i ∈ home, D.val.toRingHom ∈ P i → E.val.toRingHom ∈ Q i := by
  let := (IntermediateField.inclusion h).toAlgebra
  let m := finrank D E
  rw [← finrank_mul_finrank ℚ D E] at degree
  have deg : r ≤ m := le_of_mul_le_mul_left degree finrank_pos
  let t := m / r
  have ht : 0 < t := Nat.div_pos deg pos
  have le (v) : occurrences P v * t ≤ m :=
    (Nat.mul_le_mul_right t (bound v)).trans (Nat.mul_div_le ..)
  obtain ⟨T⟩ := tags P h ht (fun v => (le v).trans (over imag h v))
  obtain ⟨T, hh⟩ := swap_home P ht T home
  let Q (i : I) := {τ : E →+* ℂ | ∃ k, T.tag (mk τ) i (τ.comp res(h)) k}
  have hit (i) (σ : P i) (k) :
      ∃ τ : Q i, τ.val.comp res(h) = σ.val ∧ T.tag (mk τ.val) i σ.val k := by
    obtain ⟨w, hw⟩ := T.hit σ.property k
    obtain ⟨τ, rfl, e⟩ := orient h (T.compatible hw).2
    exact ⟨⟨τ, k, by rwa [e]⟩, e, hw⟩
  choose f down tag using hit
  refine ⟨Q, ⟨?_, ?_, ?_, ?_, ?_⟩, hh⟩
  · rintro i τ ⟨k, hk⟩
    exact (T.compatible hk).1
  · rintro i j τ τ' ⟨k, hk⟩ ⟨l, hl⟩ e
    rw [e] at hk
    exact ⟨(T.unique hk hl).1, orient_unique imag h e (T.unique hk hl).2.1⟩
  · intro i σ hσ
    exact ⟨_, (f i ⟨σ, hσ⟩ ⟨0, ht⟩).property, down ..⟩
  · intro w hw
    obtain ⟨i, σ, k, hk⟩ := T.full hw
    obtain ⟨τ, rfl, rfl⟩ := orient h (T.compatible hk).2
    exact ⟨i, τ, ⟨k, hk⟩, rfl⟩
  · intro i
    have many : (P i).ncard * t ≤ (Q i).ncard := by
      have inj : Function.Injective (fun a : (P i) × Fin t => f i a.1 a.2) := by
        rintro ⟨x, k⟩ ⟨y, l⟩ (e : f i x k = f i y l)
        obtain ⟨-, hxy, hkl⟩ := T.unique (e ▸ tag i x k) (tag i y l)
        exact Prod.ext (Subtype.ext hxy) hkl
      simpa using Nat.card_le_card_of_injective _ inj
    have m_le : m ≤ 2 * r * t := calc
      m ≤ r * (t+1) := (Nat.lt_mul_div_succ m pos).le
      _ ≤ r * (2*t) := Nat.mul_le_mul_left r (by omega)
      _ = _ := by ring
    rw [← finrank_mul_finrank ℚ D E, mul_comm (finrank ℚ D), Nat.cast_mul, ← mul_div_assoc,
      ← div_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply (le_div_iff₀ (Nat.cast_pos.mpr finrank_pos)).mpr
    norm_cast
    calc
      _ ≤ (P i).ncard * (2 * r * t) := Nat.mul_le_mul_left _ m_le
      _ = 2 * r * ((P i).ncard * t) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ many

public theorem Distribution.of_prerequisites : Distribution where
  occurs P v := occurs_bound P v
  extension P imag r pos bound h deg := allot P h imag r pos bound deg
  supplies_degree ld := ⟨{}, ld.finrank_sup⟩

end OAI.NumberTheory.Transcendence.VolumeComparison.SlotDistribution
