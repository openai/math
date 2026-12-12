module

public import OAI.NumberTheory.Transcendence.ACF.Transfer
public import OAI.NumberTheory.Transcendence.Eff.GaloisSpec
public import OAI.NumberTheory.Transcendence.Eff.MvPolynomial
public import OAI.NumberTheory.Transcendence.Eff.Matrix
public import OAI.NumberTheory.Transcendence.Eff.Determinism
public import OAI.NumberTheory.Transcendence.Eff.Nonuniform
import OAI.NumberTheory.Transcendence.MumfordTate.J.BasicEff

/-! # Elementary spreading algorithms

Effective integrality and reduction, working over all embeddings
into algebraic p-adic numbers.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.ACF.Spread

open Arith.Local MumfordTate.J Effective Matrix MvPolynomial

abbrev Emb (p : Nat.Primes) := qbar →+* Qpbar p

abbrev Test := (p : Nat.Primes) → Emb p → Prop

/-- Find a bound past which P holds. -/
def large (P : Test) : ETask :=
  FIND b : ℕ, ∀ p : Nat.Primes, b < p.val → ∀ ι, P p ι

lemma mono : Can (ALL (P Q : Test), large P ⟶ₑ
    ALL _ : (∀ p ι, P p ι → Q p ι), large Q) := by
  eff_intro P Q h hq
  eff_obtain b hb := h
  eff_use b
  · eff
  · exact fun p hp ι => hq p ι (hb p hp ι)

@[effect] lemma large_and : Can (ALL (P Q : Test), large P ⟶ₑ large Q ⟶ₑ
    large (fun p ι => P p ι ∧ Q p ι)) := by
  eff_intro P Q h k
  eff_obtain b hb := h
  eff_obtain c hc := k
  eff_use max b c
  · eff
  · exact fun p hp ι => ⟨hb p (max_lt_iff.mp hp).1 ι, hc p (max_lt_iff.mp hp).2 ι⟩

@[effect] lemma large_true : Can (large (fun _ _ => True)) := by
  eff_use 0
  · eff
  · simp

@[effect] lemma large_lt : Can (INPUT d : ℕ, large (fun p _ => d < p.val)) := by
  eff_intro d
  eff_use d
  · eff
  · exact fun _ h _ => h

@[effect 1200] lemma large_list :
    Can (ALL (I : Type*) [ERep I] (P : I → Test), (INPUT i, large (P i)) ⟶ₑ
      INPUT l : List I, large (fun p ι => ∀ i ∈ l, P i p ι)) := by
  eff_intro' I P
  eff_apply can_list_induction I (fun l => large (fun p ι => ∀ i ∈ l, P i p ι))
  · simp; eff
  · simp only [List.forall_mem_cons]
    eff

@[effect 1200] lemma large_finset :
    Can (ALL (I : Type*) [ERep I] (P : I → Test), (INPUT i, large (P i)) ⟶ₑ
      INPUT s : Finset I, large (fun p ι => ∀ i ∈ s, P i p ι)) := by
  eff_intro' I P (s,h)
  eff_obtain l hl := h
  simp only [Finset.mem_def, ← hl, Multiset.mem_coe]
  eff

@[effect] lemma large_finite :
    Can (ALL (I : Type*) [ERep I] (P : I → Test), listAll I ⟶ₑ
      (INPUT i, large (P i)) ⟶ₑ large (fun p ι => ∀ i, P i p ι)) := by
  eff_intro' I P +h
  eff_obtain l hl := h
  eff_apply mono (fun p ι => ∀ i ∈ l, P i p ι)
  · simp [hl]
  · eff

/-! ## Integrality -/

lemma norm_ratCast {p : Nat.Primes} (r : ℚ) (hp : r.den < p.val) :
    ‖(r : Qpbar p)‖ ≤ 1 := by
  have hd : ‖(r.den : Qpbar p)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (Qpbar p)) r.den, norm_algebraMap',
      Padic.norm_natCast_eq_one_iff]
    exact p.2.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt r.den_pos hp)
  rw [Rat.cast_def, norm_div, hd, div_one]
  exact IsUltrametricDist.norm_intCast_le_one _ _

@[effect] lemma large_rat :
    Can (INPUT r : ℚ, large (fun p _ => ‖(r : Qpbar p)‖ ≤ 1)) := by
  eff_intro r
  eff_use r.den
  · eff
  · exact fun p hp _ => norm_ratCast r hp

lemma root_norm {K : Type*} [NormedField K] [IsUltrametricDist K]
    {d : ℕ} {x : K} {a : Fin d → K} (ha : ∀ i, ‖a i‖ ≤ 1)
    (hx : x^d + ∑ i, a i * x^(i : ℕ) = 0) :
    ‖x‖ ≤ 1 := by
  by_contra! h
  have small (s : Finset (Fin d)) : ‖∑ i ∈ s, a i * x^(i : ℕ)‖ < ‖x‖^d := by
    induction s using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty, norm_zero]
        exact pow_pos (zero_lt_one.trans h) _
    | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ?_ ih)
        rw [norm_mul,norm_pow]
        exact (mul_le_of_le_one_left (by positivity) (ha i)).trans_lt
          (pow_lt_pow_right₀ h i.isLt)
  have := small Finset.univ
  rw [← norm_neg, ← add_eq_zero_iff_eq_neg.mp hx, norm_pow] at this
  exact lt_irrefl _ this

variable [EnumQbar]

@[effect] lemma large_qbar :
    Can (INPUT x : qbar, large (fun _ ι => ‖ι x‖ ≤ 1)) := by
  eff_intro x
  eff_obtain da hx : FIND da : Σ d, Fin d → ℚ,
    x^da.1 + ∑ i, (da.2 i : qbar) * x^(i : ℕ) = 0
  · eff_search
    · obtain ⟨f,hf,he⟩ := Algebra.IsIntegral.isIntegral (R := ℚ) x
      refine ⟨⟨f.natDegree, fun i => f.coeff i⟩, ?_⟩
      change Polynomial.aeval x f = 0 at he
      rw [hf.as_sum, ← Fin.sum_univ_eq_sum_range] at he
      simpa using he
    · eff
    · eff
  eff_apply mono (fun p _ => ∀ i, ‖(da.2 i : Qpbar p)‖ ≤ 1)
  · intro p ι ha
    apply root_norm ha
    simpa using congrArg ι hx
  · eff

@[effect] lemma large_val :
    Can (INPUT x : qbar, large (fun p ι => (reduce p (ι x) = 0 ↔ x = 0))) := by
  eff_intro x
  eff_apply mono (fun _ ι => ‖ι x‖ ≤ 1 ∧ ‖ι (x⁻¹)‖ ≤ 1)
  · rintro p ι ⟨hx,hy⟩
    by_cases h : x = 0
    · simp [h, reduce_zero]
    · have hm := reduce_mul hx hy
      rw [← map_mul, mul_inv_cancel₀ h, map_one, reduce_one] at hm
      exact iff_of_false (left_ne_zero_of_mul_eq_one hm.symm) h
  · eff

open Groups

@[effect] lemma large_gl :
    Can (ALL (n : Type) [DecidableEq n] [Fintype n] [ERep n], finData n ⟶ₑ
      INPUT x : GL n qbar, large (fun _ ι => IsInt (GeneralLinearGroup.map ι x))) := by
  eff_intro' n x
  simp only [isInt_iff, glEntries_map, Function.comp_apply]
  eff

omit [EnumQbar] in
lemma large_aeval_rat :
    Can (ALL (I : Type) [ERep I], INPUT f : MvPolynomial I ℚ,
      large (fun p _ => ∀ x : I → Qpbar p, (∀ i, ‖x i‖ ≤ 1) → ‖aeval x f‖ ≤ 1)) := by
  eff_intro' I
  let P (f : MvPolynomial I ℚ) : Test :=
    fun p _ => ∀ x : I → Qpbar p, (∀ i, ‖x i‖ ≤ 1) → ‖aeval x f‖ ≤ 1
  eff_apply Mv.can_induction ℚ I (fun f => large (P f))
  · unfold P
    simp
    eff
  · eff_intro r
    eff_apply mono (fun p _ => ‖(r : Qpbar p)‖ ≤ 1)
    · simp [P]; aesop
    · eff
  · eff_intro f g _ _
    eff_apply mono (fun p ι => P f p ι ∧ P g p ι)
    · rintro p ι ⟨hf,hg⟩ x hx
      rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hf x hx) (hg x hx))
    · eff
  · eff_intro f i _
    eff_apply mono (P f)
    · intro p ι hf x hx
      rw [map_mul, aeval_X, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hx i)).trans (hf x hx)
    · eff

lemma large_aeval :
    Can (ALL (I : Type) [ERep I],
      INPUT (v : I → qbar) (f : MvPolynomial I ℤ),
      large (fun p ι => reduce p (ι (aeval v f)) = aeval (reduce p ∘ ι ∘ v) f)) := by
  eff_intro' I v
  let P (f : MvPolynomial I ℤ) : Test :=
    fun p ι => reduce p (ι (aeval v f)) = aeval (reduce p ∘ ι ∘ v) f
  eff_apply Mv.can_induction ℤ I (fun f => large (P f))
  · simp [P,reduce_zero]
    eff
  · eff_intro z
    eff_use 0
    · eff
    · intro p hp ι
      unfold P
      rw [aeval_C, aeval_C, eq_intCast, map_intCast, eq_intCast]
      simpa using reduce_coe p z
  · eff_intro f g _ _
    eff_apply mono (fun p ι => P f p ι ∧ P g p ι ∧
        ‖ι (aeval v f)‖ ≤ 1 ∧ ‖ι (aeval v g)‖ ≤ 1)
    · rintro p ι ⟨hf,hg,hf',hg'⟩
      unfold P at *
      rw [map_add,map_add,map_add,reduce_add hf' hg',hf,hg]
    · eff
  · eff_intro f i _
    eff_apply mono (fun p ι => P f p ι ∧ ‖ι (aeval v f)‖ ≤ 1 ∧ ‖ι (v i)‖ ≤ 1)
    · rintro p ι ⟨hf,hf',hi⟩
      unfold P at *
      rw [map_mul,map_mul,map_mul,aeval_X,aeval_X,reduce_mul hf' hi,hf]
      rfl
    · eff

lemma large_atom :
    Can (ALL (I : Type) [ERep I],
      INPUT (v : I → qbar) (f : MvPolynomial I ℤ),
      large (fun p ι => aeval v f = 0 ↔ aeval (reduce p ∘ ι ∘ v) f = 0)) := by
  eff_intro' I v f
  eff_apply mono (fun p ι =>
    (reduce p (ι (aeval v f)) = 0 ↔ aeval v f = 0) ∧
    reduce p (ι (aeval v f)) = aeval (reduce p ∘ ι ∘ v) f)
  · rintro p ι ⟨h,e⟩
    exact e ▸ h.symm
  · eff [large_aeval]

lemma large_holds :
    Can (ALL (I : Type) [ERep I],
      INPUT (v : I → qbar) (φ : Formula I),
      large (fun p ι => holds φ v ↔ holds φ (reduce p ∘ ι ∘ v))) := by
  eff_intro' I v φ
  eff_apply mono (fun p ι => ∀ c ∈ φ,
    (∀ f ∈ c.1, aeval v f = 0 ↔ aeval (reduce p ∘ ι ∘ v) f = 0) ∧
    (∀ f ∈ c.2, aeval v f = 0 ↔ aeval (reduce p ∘ ι ∘ v) f = 0))
  · intro p ι h
    exact exists_congr fun c => and_congr_right fun hc => and_congr
      (forall₂_congr (h c hc).1)
      (forall₂_congr fun f hf => not_congr ((h c hc).2 f hf))
  · eff [large_atom]

end OAI.NumberTheory.Transcendence.ACF.Spread

namespace OAI.NumberTheory.Transcendence.ACF

open Effective Spread MumfordTate.J Arith.Local Matrix MvPolynomial

/-! ## Closed formulas -/

def closedVal : Symbols → qbar := Sum.elim id (fun _ => 0)

lemma interp_emb_zero {K : Type} [Field K] [IsAlgClosed K] (ι : qbar →+* K) :
    interp (World.emb ι) (fun _ => 0) = ι ∘ closedVal := by
  funext s
  cases s
  · rfl
  · exact (map_zero _).symm

lemma holds_map_iff {I K L : Type} [CommRing K] [CommRing L] (φ : Formula I)
    (v : I → K) (ι : K →+* L) (h : Function.Injective ι) :
    holds φ (ι ∘ v) ↔ holds φ v := by
  have e (f : MvPolynomial I ℤ) : aeval (ι ∘ v) f = ι (aeval v f) := by
    exact (comp_aeval_apply v (ι.toIntAlgHom) f).symm
  simp only [holds, ne_eq, e, map_eq_zero_iff ι h]


lemma holds_interp_emb {K : Type} [Field K] [IsAlgClosed K] (ι : qbar →+* K)
    (φ : Formula Symbols) :
    holds φ (interp (World.emb ι) (fun _ => 0)) ↔ holds φ closedVal := by
  rw [interp_emb_zero]
  exact holds_map_iff φ _ ι ι.injective

namespace Closed

variable [EnumQbar]

@[effect] lemma eff_closedVal : Eff closedVal := by
  unfold closedVal
  eff

lemma formula :
    Can (ALL P : World → Prop, describe P ⟶ₑ
      FIND φ : Formula Symbols, ∀ w, holds φ (interp w (fun _ => 0)) ↔ P w) := by
  have : Nonempty World := ⟨World.alg⟩
  eff_intro P h
  eff_apply find_forall (Formula Symbols) World (fun w φ => holds φ (interp w (fun _ => 0)) ↔ P w)
  · eff
  eff_intro w
  eff_change (ALL w, FIND φ : Formula Symbols,
    ∀ x, (Scene.empty w).accepts x → (holds φ (interp w x) ↔ P w)) at h
  eff_obtain φ hφ := h w
  eff_use φ
  · eff
  · exact hφ _ (fun i => Fin.elim0 i)

lemma decide {K : Type} [Field K] [IsAlgClosed K] (ι : qbar →+* K) :
    Can (ALL P : Prop, desc (World.emb ι) P ⟶ₑ getE P) := by
  eff_intro P h
  eff_change FIND φ : Formula Symbols, ∀ x, (Scene.empty (World.emb ι)).accepts x →
    (holds φ (interp (World.emb ι) x) ↔ P) at h
  eff_obtain φ hφ := h
  eff_via holds φ closedVal
  · unfold holds
    eff
  · rw [← holds_interp_emb ι, hφ _ (fun i => Fin.elim0 i)]

lemma emb {K : Type} [Field K] [IsAlgClosed K] (P : World → Prop) (ι : qbar →+* K)
    (h : Can (describe P)) : P World.complex ↔ P (World.emb ι) := by
  obtain ⟨φ,hφ,_⟩ := can_eFind_iff.mp ((formula.spec P).mp h)
  change P (World.emb (algebraMap qbar ℂ)) ↔ _
  rw [← hφ, ← hφ, holds_interp_emb, holds_interp_emb]

lemma spread :
    Can (ALL P : World → Prop, describe P ⟶ₑ
      large (fun p ι => P World.complex ↔ P (World.residue p ι))) := by
  eff_intro P h
  eff_obtain φ hφ := formula P
  · eff_apply h
  eff_apply mono (fun p ι => holds φ closedVal ↔ holds φ (reduce p ∘ ι ∘ closedVal))
  · intro p ι hp
    change P (World.emb (algebraMap qbar ℂ)) ↔ _
    rw [← hφ, ← hφ, holds_interp_emb, hp]
    have e : reduce p ∘ ι ∘ closedVal = interp (World.residue p ι) (fun _ => 0) := by
      funext s
      cases s
      · rfl
      · change reduce p (ι 0) = 0
        rw [map_zero,reduce_zero]
    rw [e]
  · eff [large_holds]

end Closed

end OAI.NumberTheory.Transcendence.ACF
