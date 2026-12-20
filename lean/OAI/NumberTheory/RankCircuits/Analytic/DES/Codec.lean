module

public import OAI.NumberTheory.RankCircuits.Analytic.Local
public import OAI.NumberTheory.RankCircuits.Analytic.Calibration
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

variable {K : Type} [Field K] [NumberField K] {I α : Type}

abbrev coord :=
  (RingOfIntegers.basis K).equivFun

/-- Divide each coordinate by q. -/
def high (q : ℕ) (x : 𝓞 K) :=
  coord.symm fun i => coord x i / q

/-- Remainder in each coordinate. -/
def low (q : ℕ) (x : 𝓞 K) :=
  coord.symm fun i => coord x i % q

lemma high_low (q : ℕ) (x : 𝓞 K) : low q x + q • high q x = x := by
  apply coord.injective
  rw [map_add, map_nsmul, high, low, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  ext i
  exact Int.emod_add_mul_ediv ..


lemma mod_iff {x y : 𝓞 K} {q : ℕ} :
    Local.mod q x = Local.mod q y ↔ ∀ i, coord x i ≡ coord y i [ZMOD q] :=
  funext_iff.trans (forall_congr' fun _ => ZMod.intCast_eq_intCast_iff ..)

lemma mod_mul {x y : 𝓞 K} {q r : ℕ} (cp : q.Coprime r)
    (h : Local.mod q x = Local.mod q y)
    (k : Local.mod r x = Local.mod r y) :
    Local.mod (q*r) x = Local.mod (q*r) y := by
  rw [mod_iff] at *
  rw [Nat.cast_mul]
  exact fun i => (Int.modEq_and_modEq_iff_modEq_mul (by simpa)).mp ⟨h i, k i⟩

lemma low_eq {x y : 𝓞 K} {q : ℕ} (h : Local.mod q x = Local.mod q y) :
    low q x = low q y :=
  congrArg coord.symm (funext (mod_iff.mp h))

lemma recover {x y : 𝓞 K} {q : ℕ} (h : Local.mod q x = Local.mod q y)
    (g : high q x = high q y) : x = y :=
  (high_low q x).symm.trans <| by rw [low_eq h, g, high_low]

lemma low_finite (q : ℕ) (hq : 0 < q) : (Set.range (low (K := K) q)).Finite := by
  have : NeZero q := ⟨hq.ne'⟩
  have h : Function.FactorsThrough (low (K := K) q) (Local.mod q) :=
    fun _ _ => low_eq
  rw [← Function.FactorsThrough.extend_comp (fun _ => (0 : 𝓞 K)) h]
  exact (Set.finite_range _).subset (Set.range_comp_subset_range ..)

/-- Uniform bound for remainder and lattice errors at fixed modulus. -/
def Safe (K : Type) [Field K] [NumberField K] (q : ℕ) (T : ℝ) : Prop :=
  0 < q ∧ ∀ (σ : Arch K) x, 2 * (|har σ (low q x)| + q * HR.rad K) ≤ T

lemma safe_exists {q : ℕ} (hq : 0 < q) : ∃ T, Safe K q T := by
  obtain ⟨T,hT⟩ := (((Set.finite_univ (α := Arch K)).prod
    (low_finite (K := K) q hq)).image
      (fun z => 2 * (|har z.1 z.2| + q * HR.rad K))).bddAbove
  exact ⟨T,hq,fun σ x => hT ⟨⟨σ,_⟩,⟨trivial,⟨x,rfl⟩⟩,rfl⟩⟩

variable {q : ℕ} {T : ℝ}

lemma Safe.nn (h : Safe K q T) : 0 ≤ T := by
  cash [h.2 (Classical.ofNonempty) 0, HR.rad_pos K]

lemma scale_guard (w T : ℝ) : exp w + T ≤ exp (w + T * exp (-w)) := by
  rw [exp_add]
  have := add_one_le_exp (T * exp (-w))
  rw [exp_neg] at *
  cash [exp_pos w]


def highs (q : ℕ) (f : α → I → 𝓞 K) (a : α) (i : I) := high q (f a i)
def mods (q : ℕ) (f : α → I → 𝓞 K) (a : α) (i : I) := Local.mod q (f a i)

lemma recover_many {f : α → I → 𝓞 K} {x y}
    (h : mods q f x = mods q f y) (g : highs q f x = highs q f y) :
    f x = f y :=
  funext fun i => recover (congrFun h i) (congrFun g i)

variable [Fintype I] [Nonempty I] [Finite α] [Nonempty α]

/-- A padded side bound in linear units paid at log-width W. -/
lemma Safe.box (h : Safe K q T) {B W : ℝ} (hw : B + T ≤ exp W)
    (f : α → I → 𝓞 K) (hf : ∀ a i σ, |har σ (f a i)| ≤ B / 2) :
    Config.rangeLog (highs q f) ≤
      Fintype.card I * (finrank ℚ K * (W - rdLog K / 2 - log q)) := by
  have hq : 0 < (q : ℝ) := by cash [h.1]
  let s := exp (W - log q) - 2 * HR.rad K
  let box := HR.box (fun _ : Arch K => 0) (fun _ => s)
  have hin : ∀ a i, highs q f a i ∈ box := by
    intro a i
    refine HR.mem_box.mpr fun σ => ?_
    rw [sub_zero, highs]
    have := congrArg (har σ) (high_low q (f a i))
    rw [map_add, map_nsmul, nsmul_eq_mul] at this
    dsimp [s]
    rw [exp_sub, exp_log hq]
    cash [hf a i σ, h.2 σ (f a i)]
  have ne : box.Nonempty := ⟨_, hin Classical.ofNonempty Classical.ofNonempty⟩
  have hlog := HR.box_upper _ _ (fun _ => W - log q) ne (by intro; exact (sub_add_cancel ..).le)
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul] at hlog
  change log box.card ≤ _ at hlog
  have le := Nat.card_le_card_of_injective
    (fun (x : Set.range (highs q f)) i =>
      (⟨x.val i, by obtain ⟨_,a,rfl⟩ := x; exact hin a i⟩ : ↥box))
    (fun x y e => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i)))
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := I), Nat.card_eq_fintype_card (α := ↥box),
    Fintype.card_coe] at le
  have le' := log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr le)
  rw [Nat.cast_pow, log_pow] at le'
  cash unfold [Config.rangeLog]

lemma Safe.rms (h : Safe K q T) (w : Arch K → ℝ)
    (f : α → I → 𝓞 K) (hf : ∀ a σ, RMS (fun i => har σ (f a i)) (exp (w σ))) :
    Config.rangeLog (highs q f) ≤ Fintype.card I *
      ((∑ σ, (w σ + T * exp (-w σ) + HR.gaussianVol - rdLog K / 2)) -
        finrank ℚ K * log q) := by
  have hq : 0 < (q : ℝ) := by cash [h.1]
  have sr : 0 ≤ T - q * HR.rad K := by
    cash [h.2 Classical.ofNonempty 0, h.nn]
  have hs := Set.finite_range (highs q f)
  unfold Config.rangeLog
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hs]
  refine (HR.rms_upper _ (hs.toFinset_nonempty.mpr (Set.range_nonempty _))
    (fun σ => (q : ℝ)⁻¹ * (exp (w σ) + (T - q * HR.rad K)))
    (fun σ => (w σ + T * exp (-w σ)) - log q) ?_ ?_).trans ?_
  · intro x hx σ
    obtain ⟨a,rfl⟩ := hs.mem_toFinset.mp hx
    refine RMS.of_le_mul ((hf a σ).close (y := fun i => q * har σ (high q (f a i))) sr ?_)
      (inv_nonneg.mpr hq.le) ?_
    swap
    · intro i
      rw [norm_mul, norm_natCast, inv_mul_cancel_left₀ hq.ne']
      exact le_rfl
    intro i
    have := congrArg (har σ) (high_low q (f a i))
    rw [map_add, map_nsmul, nsmul_eq_mul] at this
    rw [Real.norm_eq_abs]
    cash [h.2 σ (f a i), h.nn]
  · intro σ
    rw [exp_sub, exp_log hq]
    cash [scale_guard (w σ) T]
  · simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul]
    cash

end OAI.NumberTheory.RankCircuits.DES
