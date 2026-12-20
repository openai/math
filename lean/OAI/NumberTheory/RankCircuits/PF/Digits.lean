module

public import OAI.NumberTheory.RankCircuits.PF.Rules

/-!
# Multiplicity queries

Splitting local masks into binary digits, analogous to
`OAI.NumberTheory.RankCircuits.Modular.Digits`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

/-- Binary place. -/
def byte (a i : ℕ) := a / 2^i % 2

lemma byte_sum {a n : ℕ} (ha : a ≤ 2^n) :
    a = ∑ i : Fin (n+1), 2^i.val * byte a i.val := by
  induction n generalizing a with
  | zero => interval_cases a <;> simp [byte]
  | succ n ih =>
    rw [pow_succ] at ha
    have h := ih (a := a/2) (by omega)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, byte, pow_succ', pow_zero, Nat.div_one, one_mul,
      mul_assoc, ← Nat.div_div_eq_div_mul, ← Finset.mul_sum]
    unfold byte at h
    rw [← h]
    omega

lemma box_digits [Fintype S] [Nonempty S] [DecidableEq S]
    {L : Layout S X} {g : X → ℕ} {n : ℕ} (hg : L.Pure g) (ha : ∀ x, g x ≤ 2^n) :
    ∃ (d : (S → Fin (n+1)) → ℕ) (f : (S → Fin (n+1)) → X → ℕ),
      (∀ i, Box L (f i)) ∧
      ∀ x, g x = ∑ i, d i * f i x := by
  obtain ⟨G,hG,b,e⟩ := bounded_factors hg ha
  refine ⟨fun i => ∏ s, 2^(i s).val, fun i x => ∏ s, byte (G s x) (i s).val, ?_, ?_⟩

  · intro i
    refine ⟨Layout.pure_prod (fun s _ => ((hG s).then_apply (fun z => byte z _)).pure),
      fun x => Finset.prod_le_one (fun _ _ => by unfold byte; omega)⟩
  intro x
  rw [e, Finset.prod_congr rfl (fun i _ => byte_sum (b i x)), Fintype.prod_sum]
  simp [Finset.prod_mul_distrib]

variable [Fintype V] [Nonempty V]

lemma Market.quote_many {M : Layout V A} {b : ℝ}
    {I : Type} [Fintype I] {u : I → A → UnitAddCircle} {n e : ℕ}
    (hd : Fintype.card I ≤ (n+1)^e) (h : ∀ i, P.Quote M (u i) b) :
    P.Quote M (fun a => ∑ i, u i a) (b + P.spread * e * log (n+1)) := by
  have he : fmt I ≤ e * log (n+1) := by
    rw [← Real.log_pow, fmt, Nat.card_eq_fintype_card]
    rcases Nat.eq_zero_or_pos (Fintype.card I) with hc|hc
    · simpa [hc] using Real.log_nonneg (show (1:ℝ) ≤ (n+1)^e from one_le_pow₀ (by cash))
    exact Real.log_le_log (by cash) (by exact_mod_cast hd)
  refine (quote_sum (card_le_bits _) h).mono ?_
  cash [bits_le I, P.fee_pos, P.fee * bits I, P.fee * (e * log (n+1))]
    unfold [spread]


namespace Session

variable [Fintype S] [Nonempty S] [Fintype X]

lemma mulL (x y : K) : AddMonoidHom.mulLeft x y = x * y := rfl

lemma ask_many (s : Session P K) {L : Layout S X} {T : X → K}
    (ht : T ≠ 0) {M : Layout V A} {g : A × X → ℕ} {χ β}
    (hg : ((M.map P.inc).prod L).Pure g)
    (hχ : Admits s.v χ β)
    {n e : ℕ} (ha : ∀ x, g x ≤ 2^(e*n))
    {z : K} (hb : ∀ x d, d ≤ g x → s.v (d • z) ≤ 1) :
    P.Quote M (reply g (χ.comp (AddMonoidHom.mulLeft z)) T)
      (s.q L T + s.k * β + P.spread * (e * Fintype.card S : ℕ) * log (n+1)) := by
  classical
  obtain ⟨d,f,hf,eq⟩ := box_digits hg ha
  have hc : Fintype.card (S → Fin (e*n+1)) ≤ (n+1)^(e * Fintype.card S) := by
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    gcongr
    rw [add_comm _ 1, add_comm n 1]
    exact_mod_cast (one_add_mul_le_pow (by cash : (-2:ℤ) ≤ n) e)
  have H i :
      P.Quote M (reply (f i) (χ.comp (AddMonoidHom.mulLeft (d i • z))) T)
        (s.q L T + s.k * β) := by
    by_cases hz : ∀ x, f i x = 0
    · exact fun τ => .inl (fun a => by simpa [reply, hz] using (err_pos τ).le)
    push Not at hz
    obtain ⟨x,hx⟩ := hz

    have hd : d i ≤ g x := by
      rw [eq]
      exact le_trans (by cash : d i ≤ d i * f i x)
        (Finset.single_le_sum (fun j _ => Nat.zero_le (d j * f j x)) (Finset.mem_univ i))
    have hb' : s.v (d i • z) ≤ exp 0 := by simpa using hb x _ hd
    exact (s.ask ht (hf i) (hχ.mul hb')).mono (by cash)
  refine (Market.quote_many hc H).adjust ?_ le_rfl
  intro a
  simp only [reply, AddMonoidHom.comp_apply, mulL, smul_mul_assoc,
    map_nsmul, smul_smul, eq, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

end Session
end OAI.NumberTheory.RankCircuits.PF
