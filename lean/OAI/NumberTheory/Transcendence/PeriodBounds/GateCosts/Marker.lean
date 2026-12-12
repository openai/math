module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.CanonicalComparison

/-!
# Access a binary marker even on a non-digit alphabet

As in Compression.Pack; use direct sort to avoid radix assumptions.
No entropy efficiency needed.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL Shear CAT Filter Topology
open scoped Alphabet unitInterval

private abbrev line (A : Type) [Fintype A] : LinearOrder A :=
  LinearOrder.lift' _ (Fintype.equivFin A).injective

private lemma sortFirst {A K T Z : Type} [Fintype A] [Fintype K] [Fintype T] [Nonempty T]
    [Fintype Z] (h : Fintype.card A = Fintype.card K * Fintype.card T) (f : A → Z) :
    ∃ (e : K × T ≃ A) (d : K → Z), Nat.card {x // f x ≠ d (e.symm x).1}
      ≤ Nat.card Z * Nat.card T := by
  let := line K
  let := line T
  let := line Z
  let : LinearOrder A := LinearOrder.lift'
    (fun x => toLex (f x, Fintype.equivFin A x))
    fun _ _ e => (Fintype.equivFin A).injective (congrArg Prod.snd (toLex.injective e))
  let j := (Fintype.orderIsoFinOfCardEq (Lex (K × T))
    (by rw [← Fintype.card_congr toLex,Fintype.card_prod] : _ = Fintype.card K * Fintype.card T)).symm.trans
      (Fintype.orderIsoFinOfCardEq A h)
  let e := toLex.trans j.toEquiv
  choose a least using fun k => Finite.exists_min (fun t => f (e (k,t)))
  let d k := f (e (k,a k))
  refine ⟨e,d,?_⟩
  have near {x : A} {k} (hk : (e.symm x).1 < k) : f x ≤ d k := by
    have hx := j.strictMono (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hk)
      : toLex (e.symm x) < toLex (k,a k))
    change e (e.symm x) < _ at hx
    rw [Equiv.apply_symm_apply] at hx
    exact (Prod.Lex.toLex_lt_toLex.mp hx).elim (fun l => l.le) (fun l => l.1.le)
  have q x : d (e.symm x).1 ≤ f x := by
    simpa [d] using least (e.symm x).1 (e.symm x).2
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_injective (fun x => (f x.val, (e.symm x.val).2)) ?_
  rintro ⟨x,hx⟩ ⟨y,hy⟩ heq
  replace heq := Prod.mk.inj heq
  apply Subtype.ext
  exact e.symm.injective (Prod.ext
    (le_antisymm
      (le_of_not_gt fun l => hx (le_antisymm (heq.1.trans_le (near l)) (q x)))
      (le_of_not_gt fun l => hy (le_antisymm (heq.1.symm.trans_le (near l)) (q y)))) heq.2)

open Presentation

private lemma packMarker (F : ThermalInput) (n : ℕ) {A : Type} [Finite A] [Nonempty A]
    (big : 4 ≤ Nat.card A) :
    ∃ K T : Safe F.b.arch, K.Warm ∧ T.Warm ∧ K.rate ≤ 2^n * 8 ∧
      ∀ f : A → Bool, ∃ (e : ∀ i, K i × T i ≃ F.page n A i)
        (d : ∀ i, K i → Site F n i → Bool),
        Agree (stackKey F n f) (fun i x => d i ((e i).symm x).1) := by
  let P := F.page n A
  let b := Nat.card A
  have hb : 1 < b := lt_of_lt_of_le (by decide) big
  let l := (F.sites n).length
  let m i := Nat.clog b (4 ^ l i)
  have ml i : m i ≤ l i := Nat.clog_le_of_le_pow (Nat.pow_le_pow_left big _)
  let K : Safe F.b.arch := ⟨rowReg m A⟩
  let T : Safe F.b.arch := ⟨rowReg (l - m) A⟩
  have card i : Fintype.card (P i) = Fintype.card (K i) * Fintype.card (T i) := by
    rw [card_rowReg l A i,card_rowReg m A i,card_rowReg (l-m) A i,
      ← pow_add, Pi.sub_apply, Nat.add_sub_of_le (ml i)]
  have k : K.Warm := (F.warm_page n A).of_dvd fun i => dvd_of_mul_right_eq _ (card i).symm
  have t : T.Warm := (F.warm_page n A).of_dvd fun i => dvd_of_mul_left_eq _ (card i).symm
  refine ⟨K,T,k,t,?_,?_⟩
  · refine le_of_tendsto_of_tendsto k.hasRate ((F.sites n).law.mul_const _) ?_
    filter_upwards [(F.sites n).large.eventually (eventually_ge_atTop b)] with i hi
    have li : 0 < l i := Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt hb) hi
    have step : b^m i ≤ 8 ^ l i := calc
      _ ≤ b ^ ((m i).pred + 1) := Nat.pow_le_pow_right (Nat.zero_lt_of_lt hb) (by rw [Nat.pred_eq_sub_one]; omega)
      _ ≤ _ := by
        rw [pow_succ, show 8 = 4 * 2 from rfl, mul_pow]
        exact Nat.mul_le_mul
          (Nat.pow_pred_clog_lt_self hb (one_lt_pow₀ (by decide) li.ne')).le
          (Nat.le_trans hi (Nat.lt_two_pow_self).le)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply le_trans (Real.log_le_log (K.dim_pos i)
      (show K.dim i ≤ 8 ^ l i by rw [Frame.dim,card_rowReg m A i]; exact_mod_cast step))
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self (by norm_num)) (Nat.cast_nonneg _)
  · intro f
    choose e d h using fun i => sortFirst (card i) (stackKey F n f i)
    refine ⟨e,d,squeeze_zero (fun _ => div_nonneg (Nat.cast_nonneg _) ((P.dim_pos _).le)) ?_
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2/4)
        (by norm_num)).comp (F.sites n).large)⟩
    intro i
    rw [Function.comp_apply,div_pow, div_le_div_iff₀ (P.dim_pos i) (by positivity)]
    rw [Frame.dim,card i]
    norm_cast
    have s := Nat.mul_le_mul (h i) (show 4 ^ l i ≤ Fintype.card (K i) by
      rw [card_rowReg m A i]; exact Nat.le_pow_clog hb _)
    apply s.trans
    simp [Nat.card_eq_fintype_card, Site]
    exact le_of_eq (by ring)

variable [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] (n : ℕ)

lemma markDistance {K : Safe F.b.arch} (w : K.Warm) (r : K.rate ≤ 2^n * 8) :
    dist (diagonalTap K 1) (diagonalTap K 0) ≤ 4 * F.unit n := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (F.unit_pos _).le)
  rw [diagonalTap, diagonalTap, bulb, bulb, Dome.dist_ghz_sq _ _ w le_rfl le_rfl, mul_pow, ThermalInput.unit_sq]
  nlinarith only [mul_le_mul_of_nonneg_right r (sq_nonneg F.k)]

lemma showsMarker {A : Type} [Finite A] [Nonempty A] (f : A → Bool) :
    ∃ x, Shows 0 x (stackKey F n f) ∧ dist (quantumWire F n A 1) x ≤ 4 * F.unit n := by
  by_cases big : 4 ≤ Nat.card A
  · obtain ⟨K,T,k,t,r,w⟩ := packMarker F n big
    obtain ⟨e,d,h⟩ := w f
    refine ⟨run (AdmissibleGate.perm e) (diagonalTap K 0 ⊠ diagonalTap T 1),
      ⟨K,T,e,_,_,.bulb k le_rfl le_rfl,trivial,rfl,d,h⟩,?_⟩
    have pre : run (AdmissibleGate.perm e) (diagonalTap K 1 ⊠ diagonalTap T 1) = quantumWire F n A 1 := by
      unfold diagonalTap bulb
      rw [Dome.pack_ghz F.C _ k t]
      exact Dome.run_ghz F.C _ _ (k.pair t) _ _
    rw [← pre,dist_run,dist_pack_right]
    exact markDistance F n k r
  · refine ⟨quantumWire F n A 0, DigitWindows.shows (.bulb (F.warm_page ..) le_rfl le_rfl) _,
      markDistance F n (F.warm_page ..) ?_⟩
    rw [F.rate_page]
    have h : width A ≤ 8 := (Real.log_le_self (by positivity)).trans (by
      exact_mod_cast (show Nat.card A ≤ 8 by omega))
    exact mul_le_mul_of_nonneg_left h (by positivity)

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
