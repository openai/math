module

public import OAI.NumberTheory.RankCircuits.Aero.Scope

/-! # Newton decoding in one shot -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {S K A α : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
  (p : Price W v)

open Polynomial Chip

private lemma tap_shift {A : Type} [CommRing A] [Algebra K A]
    (s : S) {b : ℝ} (hb : b ≤ 0) {x : K} (hv : v x ≤ 1) (z : A) :
    Device.Le p (tap s b (z - algebraMap K A x)) (tap s b z) := by
  refine (tap_sub ..).trans ((Device.Le.prod_right ?_ _).trans (prod_one ..).le)
  refine here_le_mul (here_tap ..) (here_pure ..) (fun _ => ()) (fun n => x^n) ?_ ?_
  · simp [Algebra.smul_def]
  · intro n _
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg hb (Nat.cast_nonneg _))
      (Real.log_nonpos (v.nonneg _) (by rw [map_pow]; exact pow_le_one₀ (v.nonneg _) hv))

variable [Fintype α]

/-- Product of differences. -/
def delta (x : α → K) (i : α) : K :=
  (∏ j ∈ Finset.univ.erase i, (x i - x j))⁻¹

lemma delta_ne {x : α → K} (hx : Function.Injective x) (i : α) :
    delta x i ≠ 0 :=
  inv_ne_zero <| Finset.prod_ne_zero_iff.mpr fun _ hj =>
    sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1 (hx h.symm)

private def deg (i : α) (n : ℕ) (j : α) := if j = i then n else n+1

private def code (x : α → K) (i : α) (n : ℕ) : (α → K)[X] :=
  delta x i ^ (n+1) • ∏ j, (C x + Polynomial.X - algebraMap K _ (x j)) ^ deg i n j


private lemma code_coeff {x : α → K} (hx : Function.Injective x)
    (i : α) (n k : ℕ) (hk : k ≤ n) (a : α) :
    (code x i n).coeff k a = if k=n ∧ a=i then 1 else 0 := by
  let f := Pi.evalRingHom (fun _ : α => K) a
  have hf (z : K) : Polynomial.map f (algebraMap K _ z) = C z := by
    change Polynomial.map f (C _) = _
    rw [Polynomial.map_C]; rfl
  change f ((code x i n).coeff k) = _
  rw [← coeff_map, code,Algebra.smul_def, Polynomial.map_mul,hf,
      coeff_C_mul, Polynomial.map_prod]
  simp_rw [Polynomial.map_pow, Polynomial.map_sub, hf, Polynomial.map_add,
    Polynomial.map_C, Polynomial.map_X, show f x = x a from rfl]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), add_sub_cancel_left, coeff_X_pow_mul']
  by_cases e : a = i
  · subst a
    rw [show deg i n i = n by simp [deg]]
    split
    · have : k=n := by omega
      subst k
      rw [Nat.sub_self, ← constantCoeff_apply, map_prod]
      simp only [map_pow,map_sub,map_add]
      simp
      have hx' := delta_ne hx i
      rw [delta] at hx' ⊢
      rw [Finset.prod_congr rfl (show ∀ j ∈ Finset.univ.erase i,
        (x i - x j)^deg i n j = (x i - x j)^(n+1) from fun j hj => by
          rw [deg,ite_eq_right (Finset.mem_erase.mp hj).1])]
      simp only [ne_eq, inv_eq_zero] at hx'
      rw [Finset.prod_pow,← mul_pow, inv_mul_cancel₀ hx',one_pow]
    · simp [show k ≠ n by omega]
  · simp [deg,e, show ¬ n+1 ≤ k by omega]


private abbrev panel (x : α → K) (lo : Pair S) (c : ℝ) :=
  atom lo.site (fun i : α × ℕ => -c * i.2) (fun i => code x i.1 i.2)

private lemma supply_panel {x : α → K} (hv : ∀ i, v (x i) ≤ 1)
    {lo : Pair S} (hl : lo.score ≤ 0) {c}
    (hc : ∀ i, Real.log (v (delta x i)) - Nat.card α * lo.score ≤ c) :
    Device.Le p (panel x lo c) ((tap lo.site lo.score (C x + Polynomial.X)).bonus c) := by
  refine Device.Le.trans ?_ (((Device.stock_tap ..).pi_le
    (fun j => tap_shift p lo.site hl (hv j) _)).bonus c)
  refine here_le_mul (here_atom ..) ((here_pi fun j => here_tap ..).bonus _)
    (fun (i,n) j => deg i n j) (fun (i,n) => delta x i ^ (n+1)) (fun _ => rfl) ?_
  rintro ⟨i,n⟩ _
  change -c*n + Real.log (v (delta x i ^ (n+1))) ≤
    (∑ j, lo.score * deg i n j) + c
  have h : ∀ j, lo.score * ↑(n+1) ≤ lo.score * deg i n j :=
    fun j => mul_le_mul_of_nonpos_left (by norm_cast; unfold deg; split <;> omega) hl
  have sum := Finset.sum_le_sum (s := Finset.univ) fun j _ => h j
  have fee := mul_le_mul_of_nonneg_right (hc i) (Nat.cast_nonneg (n+1))
  rw [map_pow,Real.log_pow]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card,
    Nat.cast_add,Nat.cast_one] at *
  linarith


def soften (lo : Pair S) (c : ℝ) : Pair S := ⟨lo.site,-c⟩

omit [Fintype α] in
private lemma soft_val (lo hi : Pair S) (c) (i k : ℕ) :
    (scopeDev (soften lo c) hi (0 : α → K)).val (i,k) = if k=i then 1 else 0 := by
  change ((C (0 : α → K) + Polynomial.X)^i).coeff k = _
  rw [map_zero, zero_add, coeff_X_pow]

private lemma decodes {x : α → K} (hx : Function.Injective x)
    (lo hi : Pair S) (c : ℝ) :
    labels (sectorMarket p) (.atom lo.site α) id +
      scope p (soften lo c) hi (0 : α → K) ≤
        mint (sectorMarket p) ((panel x lo c).row hi) := by
  rw [labels,post,scope,← mint_prod]
  refine via (le_deg _ _ (Equiv.prodAssoc ..).symm ?_ ?_
    (fun w => (w.2.2:ℝ)-w.2.1) ?_ ?_ ?_ ?_)
  · exact fun s _ _ h => ⟨fun e => Prod.ext (h.1 e) (h.2.1 e),h.2.2⟩
  · rintro ⟨i,n,k⟩; exact zero_add _
  · apply Layout.IsScore.sub
    · exact Layout.At.isScore (s:=hi.site) (fun _ _ h => congrArg _ (h.2.2 rfl))
    · exact Layout.At.isScore (s:=lo.site) (fun _ _ h => congrArg _ (h.2.1 rfl))
  · rintro ⟨i,n,k⟩ hk
    change _ * (scopeDev _ _ _).val (n,k) = _
    rw [soft_val,ite_eq_right,mul_zero]
    rintro rfl; exact hk (sub_self _)

  · rintro ⟨i,n,k⟩ hk
    have h : k<n := Nat.cast_lt.mp (sub_neg.mp hk)
    ext a
    change (code x i n).coeff k a = 0
    rw [code_coeff hx _ _ _ h.le, ite_eq_right (fun e => h.ne e.1)]
  · rintro ⟨i,n,k⟩ hk
    have h : k=n := Nat.cast_inj.mp (sub_eq_zero.mp hk)
    subst k
    change _ * (scopeDev _ _ _).val (n,n) = (code x i n).coeff n
    rw [soft_val, ite_eq_left rfl,mul_one]
    ext a
    change (if a=i then 1 else 0) = (code x i n).coeff n a
    rw [code_coeff hx _ _ _ le_rfl]
    simp


variable [Nonempty α]

lemma recovery {x : α → K} (hx : Function.Injective x) (hv : ∀ i, v (x i) ≤ 1)
    {lo hi : Pair S} (hl : lo.score ≤ 0) {c : ℝ}
    (hc : ∀ i, Real.log (v (delta x i)) - Nat.card α * lo.score ≤ c)
    (hs : Low (soften lo c) hi) :
    stamp (sectorMarket p) lo.site (@id α) + coin (pulse p (soften lo c) hi) ≤
      scope p lo hi x + coin c := by
  rw [stamp_eq,← scope_zero (A:=α → K) p hs]
  refine (decodes p hx ..).trans (le_trans (via ((supply_panel p hv hl hc).row hi)) ?_)
  rw [same (row_bonus ..),mint_bonus]
  exact le_rfl

omit [Fintype α] [Nonempty α] in
lemma pre_scope {β : Type} (f : β → α) (lo hi : Pair S) (x : α → K) :
    pre f (scope p lo hi x) = scope p lo hi (x ∘ f) :=
  issue_scope ..

lemma recover {x : α → K} (hx : Function.Injective x) (hv : ∀ i, v (x i) ≤ 1)
    {lo hi : Pair S} (hl : lo.score ≤ 0) {c : ℝ}
    (hc : ∀ i, Real.log (v (delta x i)) - Nat.card α * lo.score ≤ c)
    (hs : Low (soften lo c) hi)
    {β : Type} [Finite β] [Nonempty β] (f : β → α) :
    stamp (sectorMarket p) lo.site f + coin (pulse p (soften lo c) hi) ≤
      scope p lo hi (x ∘ f) + coin c := by
  simpa [pre_scope] using pre_le_pre f (recovery p hx hv hl hc hs)


/-- Alphabet coded integrally with unit differences. -/
structure UnitCode (v : AbsoluteValue K ℝ) (x : α → K) : Prop where
  small (a) : v (x a) ≤ 1
  unit {a b} : a ≠ b → v (x a - x b) = 1

omit [Fintype α] [Nonempty α] in
lemma UnitCode.inj {x : α → K} (h : UnitCode v x) : Function.Injective x := by
  intro a b he
  by_contra ne
  simpa [he] using h.unit ne

omit [Nonempty α] in
lemma UnitCode.delta {x : α → K} (h : UnitCode v x) (a) : v (delta x a) = 1 := by
  rw [Aero.delta,map_inv₀,map_prod,Finset.prod_eq_one,inv_one]
  exact fun _ hm => h.unit (Ne.symm (Finset.mem_erase.mp hm).1)

lemma stamp_decode {x : α → K} (h : UnitCode v x) (u : Pair S) (hu : u.score ≤ 0) :
    stamp (sectorMarket p) u.site (@id α) ≤ port p u x + coin (-u.score * Nat.card α) := by
  let r : Pair S := ⟨u.site,1⟩
  have h0 : u.score < r.score := hu.trans_lt zero_lt_one
  have hc (a) : Real.log (v (delta x a)) - Nat.card α * u.score ≤ -u.score * Nat.card α := by
    rw [h.delta,Real.log_one]
    exact le_of_eq (by ring)
  have hn := recovery p h.inj h.small hu hc (hi:=r) (Or.inl (by
    exact (neg_nonpos.mpr (mul_nonneg (neg_nonneg.mpr hu) (Nat.cast_nonneg _))).trans_lt zero_lt_one))

  have hg := scope_pay p (Or.inl h0) x
  simpa [pulse,r,soften,hingeCost] using hn.trans (add_le_add_left hg _)
