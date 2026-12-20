module

public import OAI.NumberTheory.RankCircuits.Analytic.Scan

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.GScan

open Real NumberField Filter

variable {F : Type} [Field F] {I L : Type} [Fintype I] [Fintype L]
variable {A U : Type}

theorem cert (s : I → Scan) (σ : Arch F) (d : ℝ)
    (z : I × L → A → 𝓞 F) (u : A → U) (c : I → L → U → ℂ)
    (hr : ∀ i x, RMS (fun l ↦ σ (z (i,l) x) - c i l (u x))
      (exp (s i).w + exp ((s i).w - (s i).g)))
    (hz : ∀ i l x, ‖σ (z (i,l) x) - c i l (u x)‖ ≤ 2 * exp ((s i).w + (s i).g))
    (hc : ∀ i l x, ‖c i l (u x)‖ ≤ exp ((s i).w + d * (s i).b.a - 3*(s i).g)) :
    ∃ C : Config.Cert (fun P ↦ (s P.1).b) z u σ d,
      C.bound ≤ Fintype.card L * ∑ i, (s i).fee := by
  obtain ⟨reach, hre⟩ := Finite.exists_le (fun i ↦ 3 * (s i).g)
  refine ⟨{
    reach := reach
    theta := ∑ i, Fintype.card L * (s i).theta
    g := fun P ↦ (s P.1).lhs
    h := fun P ↦ (s P.1).rhs
    gauge_g := fun P ↦ (s P.1).gauge_lhs
    gauge_h := fun P ↦ (s P.1).gauge_rhs
    factor := ?_ }, ?_⟩
  · intro M ε _ hε
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (0:ℝ) < t := by exact_mod_cast ht
    let y (P : I × L) (x : A) := σ (z P x) - c P.1 P.2 (u x)
    refine ⟨fun P x ↦ (s P.1).Core t (y P x),
      fun P b ↦ (s P.1).Left t (c P.1 P.2 b),
      fun P x ↦ (s P.1).Right t (y P x),
      fun P x j k ↦ (s P.1).factor_scan _ _ _ _,
      ?_, fun P x _ _ hp _ ↦ (s P.1).factor_left ht' hε (hc _ _ x) hp,
      fun P x _ _ hq _ ↦ (s P.1).factor_right ht' hε (hre _) (hz _ _ x) hq⟩
    intro x p q _ _
    rw [norm_prod, Fintype.prod_prod_type]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _))
      (fun i _ ↦ (s i).factor_core ht' (hr i x) (fun l ↦ hz i l x)
        (fun l ↦ p (i,l)) (fun l ↦ q (i,l)))).trans ?_
    rw [← exp_sum, ← Finset.mul_sum, exp_le_exp]
    cash
  · simp only [Config.Cert.bound, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (s i).bound (Nat.cast_nonneg _)

open DeskTheory DeskTheory.Coupon

variable [NumberField F] {K : Type} [Field K] [NumberField K]

lemma wt_base (ι : K →+* F) (f : Arch K → ℝ) :
    wt F * ∑ σ : Arch F, f (σ.comp ι) = wt K * ∑ σ, f σ := by
  classical
  let := ι.toAlgebra
  rw [← Fintype.sum_fiberwise (fun σ : Arch F ↦ σ.comp ι), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let := σ.toAlgebra
  let e : { τ : Arch F // τ.comp ι = σ } ≃ (F →ₐ[K] ℂ) :=
    { toFun := fun τ ↦ ⟨τ.val, RingHom.ext_iff.mp τ.property⟩
      invFun := fun τ ↦ ⟨τ.toRingHom, RingHom.ext (fun x ↦ τ.commutes x)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Finset.sum_congr rfl (g := fun _ ↦ f σ) (fun τ _ ↦ congrArg f τ.property),
    Finset.sum_const, Finset.card_univ, Fintype.card_congr e, AlgHom.card, nsmul_eq_mul,
    wt, wt, ← Module.finrank_mul_finrank ℚ K F, Nat.cast_mul]
  have : 0 < (Module.finrank K F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  field_simp

variable (ι : K →+* F)
variable {s : I → Finset (L → 𝓞 K)} {M : Type}

def port (z : I → L → M → 𝓞 K) (p : I × L) (x : Symbols s M) :=
  RingOfIntegers.mapRingHom ι (reading z p.1 p.2 x)

variable {ι} {b : I → Band} {w : I → ℝ} {g : I → Arch K → ℝ} {z : I → L → M → 𝓞 K}

omit [NumberField F] in
lemma cert_port (hs : ∀ i, HR.Alphabet (w i) (g i) (s i))
    (hg : ∀ i σ, 10 ≤ g i σ) (hsym : ∀ i σ, g i (star σ) = g i σ)
    (τ : Arch F) (d : ℝ) (q : M → U)
    (hf : ∀ i l, Forecast (b i) (w i) (g i (τ.comp ι)) (fun m ↦ τ.comp ι (z i l m)) d q) :
    ∃ C : Config.Cert (fun p ↦ b p.1) (port (s := s) ι z) (fun a ↦ q a.1) τ d,
      C.bound ≤ Fintype.card L *
        ∑ i, ((b i).feeG (w i) + 100 / (b i).a * exp (-g i (τ.comp ι))) := by
  let σ := τ.comp ι
  unfold Forecast at hf
  choose c hc using hf
  have h (i l) (x : Symbols s M) :
      ‖τ (port ι z (i,l) x) - c i l (q x.1) - σ ((x.2 i).val l)‖ ≤ exp (w i - g i σ) := by
    change ‖σ (↑(z i l x.1) + ↑((x.2 i).val l)) - _ - _‖ ≤ _
    rw [map_add, sub_right_comm, add_sub_cancel_right]
    exact (hc i l x.1).1
  refine cert (fun i ↦ ⟨b i, w i, g i σ, hg i σ⟩) τ d _ _ c
    (fun i x ↦ ((hs i).rms_norm (x.2 i).property σ).close (exp_pos _).le (fun l ↦ h i l x))
    ?_ (fun i l x ↦ (hc i l x.1).2)
  intro i l x
  change _ ≤ 2 * exp (w i + g i σ)
  rw [two_mul]
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add ((h i l x).trans (exp_le_exp.mpr (by cash [hg i σ])))
      ((hs i).bound_norm (x.2 i).property σ (hsym i σ) l))

omit [NumberField K] [Fintype L] in
lemma e_symbols [Nonempty M] [Finite M] (hs : ∀ i, (s i).Nonempty) :
    log (Nat.card (Symbols s M)) = log (Nat.card M) + ∑ i, log (s i).card := by
  unfold Symbols
  rw [Nat.card_prod, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.cast_mul, Nat.cast_prod]
  have hp (i) : 0 < ((s i).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hs i))
  rw [log_mul (Nat.cast_pos.mpr Nat.card_pos).ne'
    (Finset.prod_pos (fun i _ ↦ hp i)).ne', log_prod (fun i _ ↦ (hp i).ne')]

lemma range_fst {A B : Type} [Nonempty B] (f : A → U) :
    Config.rangeLog (fun x : A × B ↦ f x.1) = Config.rangeLog f := by
  rw [Config.rangeLog, Config.rangeLog]
  have : Set.range (fun x : A × B ↦ f x.1) = Set.range f := by ext; simp
  rw [this]

variable [Nonempty M] [Finite M] {S : Scene} {P : Setup F S}

lemma ok {x : Desk P (Symbols s M)} (hx : Marker x (fun p ↦ b p.1) (port ι z))
    (hs : ∀ i, HR.Alphabet (w i) (g i) (s i))
    (hg : ∀ i σ, 10 ≤ g i σ) (hsym : ∀ i σ, g i (star σ) = g i σ) :
    DeskOK ι b w g z x := by
  refine ⟨fun i l ↦ hx.tag (i,l), ?_, ?_⟩
  · rw [hx.e, e_symbols (fun i ↦ (hs i).nonempty), Fintype.sum_prod_type]
    simp [Finset.sum_sub_distrib, add_sub_assoc]
  intro d hd U q hf
  choose C hC using (fun τ ↦ cert_port hs hg hsym τ d (q (τ.comp ι))
    (fun i l ↦ hf i l (τ.comp ι)))
  refine (hx.liquid (fun τ a ↦ q (τ.comp ι) a.1) (fun _ ↦ d) (fun _ ↦ hd) C).trans ?_
  have ne (i) : Nonempty ↥(s i) := (hs i).nonempty.to_subtype
  simp_rw [range_fst]
  let cost (σ : Arch K) := ∑ i, ((b i).feeG (w i) + 100 / (b i).a * exp (-g i σ))
  refine le_trans (b := wt K * ∑ σ, (d * Config.rangeLog (q σ) + Fintype.card L * cost σ))
    ?_ (le_of_eq ?_)
  · rw [← wt_base ι]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ ↦ ?_)
      (by unfold wt; positivity)
    exact add_le_add le_rfl (hC τ)
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add,
      ← mul_assoc, mul_left_comm (wt K)]
    unfold cost
    congr 2
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Embeddings.card, nsmul_eq_mul, ← Finset.mul_sum]
    have h : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    cash unfold [wt]

end OAI.NumberTheory.RankCircuits.GScan
