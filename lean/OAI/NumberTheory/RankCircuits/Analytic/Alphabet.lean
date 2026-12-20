module

public import OAI.NumberTheory.RankCircuits.Analytic.Box
public import OAI.NumberTheory.RankCircuits.Analytic.RMSVol

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HR

section Balance

variable {A G B : Type*} [AddCommGroup G] [AddCommGroup B]

/-- Translation symmetry (of counts) on a readout. -/
def Balanced (f : A → B) : Prop :=
  ∀ b, ∃ e : Equiv.Perm A, ∀ x, f (e x) = f x + b

lemma Balanced.card {f : A → B} (hf : Balanced f) (a b : B) :
    Nat.card {x // f x = a} = Nat.card {x // f x = b} := by
  obtain ⟨e, he⟩ := hf (b - a)
  refine Nat.card_congr (e.subtypeEquiv fun x ↦ ?_)
  rw [he, ← eq_sub_iff_add_eq]
  simp

/-- Copy points above a fixed residue to fill all residues. -/
lemma copies [Fintype B] (ρ : G →+ B) (rep : B → G) (hr : ∀ b, ρ (rep b) = b)
    (s : Finset G) (a : B) (hs : ∀ x ∈ s, ρ x = a) :
    ∃ t : Finset G, t.card = s.card * Fintype.card B ∧
      Balanced (fun x : t ↦ ρ x) ∧
      ∀ y ∈ t, ∃ x ∈ s, ∃ b, y = x + rep b := by
  let f (p : s × B) := (p.1 : G) + rep p.2
  have hf (p) : ρ (f p) = a + p.2 := by unfold f; rw [map_add, hs p.1 p.1.property, hr]
  have hi : Function.Injective f := by
    intro p q h
    have : p.2 = q.2 := add_left_cancel ((hf p).symm.trans (h.symm ▸ hf q))
    unfold f at h
    rw [this] at h
    exact Prod.ext (Subtype.ext (add_right_cancel h)) this
  let t := (Set.finite_range f).toFinset
  have hm {y} : y ∈ t ↔ ∃ p, f p = y := Set.Finite.mem_toFinset _
  let e : s × B ≃ t := Equiv.ofBijective
    (fun p ↦ ⟨f p, hm.mpr ⟨p,rfl⟩⟩)
    ⟨fun _ _ h ↦ hi (congrArg Subtype.val h), fun y ↦
      (hm.mp y.property).imp fun _ h ↦ Subtype.ext h⟩
  refine ⟨t, by simpa using (Fintype.card_congr e).symm, ?_, ?_⟩
  · intro b
    let k := Equiv.prodCongr (Equiv.refl (↥s)) (Equiv.addRight b)
    refine ⟨(e.symm.trans k).trans e, ?_⟩
    intro y
    obtain ⟨p,rfl⟩ := e.surjective y
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    change ρ (f (k p)) = ρ (f p) + b
    rw [hf, hf, add_assoc]
    rfl
  · intro y hy
    obtain ⟨p, rfl⟩ := hm.mp hy
    exact ⟨p.1, p.1.property, p.2, rfl⟩

lemma balance [Fintype B] (ρ : G →+ B) (rep : B → G) (hr : ∀ b, ρ (rep b) = b)
    (s : Finset G) :
    ∃ t : Finset G, s.card ≤ t.card ∧
      Balanced (fun x : t ↦ ρ x) ∧
      ∀ y ∈ t, ∃ x ∈ s, ∃ b, y = x + rep b := by
  classical
  let S a := s.filter (ρ · = a)
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (fun a ↦ (S a).card)
    Finset.univ_nonempty
  obtain ⟨t, hc, hb, ht⟩ := copies ρ rep hr (S a) a (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
  refine ⟨t, ?_, hb, fun y hy ↦ ?_⟩
  · calc
      _ = ∑ b : B, (S b).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
      _ ≤ ∑ _ : B, (S a).card := Finset.sum_le_sum ha
      _ = _ := by simp [hc, mul_comm]
  · obtain ⟨x, hx, h⟩ := ht y hy
    exact ⟨x, (Finset.mem_filter.mp hx).1, h⟩

end Balance

open Real NumberField Module MeasureTheory

variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Fintype L]

/-- Gaussian log-volume per lane at log RMS w. -/
def vol (K : Type*) [Field K] [NumberField K] (w : ℝ) :=
  finrank ℚ K * (w + gaussianVol - rdLog K / 2)

private def wind (a : Arch K → Set (L → ℝ)) : Set (L → Arch K → ℝ) :=
  (fun x σ i ↦ x i σ) ⁻¹' Set.univ.pi a

private lemma wind_vol (a : Arch K → Set (L → ℝ)) :
    volume (wind a) = ∏ σ, volume (a σ) := by
  rw [wind, vol_flip, volume_pi, Measure.pi_pi]

theorem rms_upper [Nonempty L] (s : Finset (L → 𝓞 K)) (hne : s.Nonempty)
    (r w : Arch K → ℝ)
    (hr : ∀ x ∈ s, ∀ σ, RMS (fun i ↦ har σ (x i)) (r σ))
    (hw : ∀ σ, r σ + rad K ≤ exp (w σ)) :
    log s.card ≤ Fintype.card L * ∑ σ, (w σ + gaussianVol - rdLog K / 2) := by
  rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_const, Finset.card_univ,
    Embeddings.card, nsmul_eq_mul, ← mul_div_assoc _ (rdLog K), le_sub_iff_add_le]
  refine ((tiles K).power L).log_upper s hne
    (wind (fun σ ↦ {z | RMS z (exp (w σ))})) ?_ _ ?_
  · intro x hx y hy σ _
    refine ((hr x hx σ).close (rad_pos K).le (fun i ↦ ?_)).mono (hw σ)
    exact (norm_le_pi_norm _ σ).trans ((norm_le_pi_norm (y - _) i).trans hy)
  · rw [wind_vol, Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (by intros; positivity)]
    exact Finset.prod_le_prod fun σ _ ↦ by simpa using rms_volume_upper (I := L) (exp_pos (w σ))

/-- RMS and pointwise bounds at a coordinate. -/
def Cut (x : L → ℝ) (r g : ℝ) :=
  RMS x r ∧ ∀ i, |x i| ≤ r * exp g

lemma Cut.close {x y : L → ℝ} {r g R s : ℝ}
    (hx : Cut x r g) (hg : 0 ≤ g) (hs : 0 ≤ s) (hy : ∀ i, |y i - x i| ≤ s)
    (hR : r + s ≤ R) :
    Cut y R g := by
  refine ⟨(hx.1.close hs hy).mono hR, fun i ↦ ?_⟩
  calc
    _ ≤ s + r * exp g := by
      rw [← sub_add_cancel (y i) (x i)]
      exact (abs_add_le ..).trans (add_le_add (hy i) (hx.2 i))
    _ ≤ _ := by nlinarith [one_le_exp_iff.mpr hg, exp_pos g]

private lemma raw (w g : Arch K → ℝ)
    (hg : ∀ σ, 10 ≤ g σ) (hd : ∀ σ, spanN (g σ) ∣ Fintype.card L) :
    ∃ s : Finset (L → 𝓞 K), s.Nonempty ∧
      Fintype.card L * ∑ σ, (w σ + gaussianVol - 4 * exp (-g σ) - rdLog K / 2)
        ≤ log s.card ∧
      ∀ x ∈ s, ∀ σ, Cut (fun i ↦ har σ (x i)) (exp (w σ) + rad K) (g σ) := by
  let S := {x : L → 𝓞 K |
    ∀ σ, Cut (fun i ↦ har σ (x i)) (exp (w σ) + rad K) (g σ)}
  have hf : S.Finite := by
    refine (Set.Finite.pi' (fun _ ↦ box_finite 0
      (fun σ ↦ (exp (w σ) + rad K) * exp (g σ) * 2))).subset ?_
    intro x hx i σ
    simpa using (hx σ).2 i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Embeddings.card,
    nsmul_eq_mul, ← mul_div_assoc, mul_sub]
  let b := wind fun σ ↦ {x : L → ℝ | Cut x (exp (w σ)) (g σ)}
  have hu : ∀ y ∈ b, ∀ x : L → 𝓞 K, ‖y - fun i σ ↦ har σ (x i)‖ ≤ rad K → x ∈ hf.toFinset := by
    intro y hy x hx
    rw [Set.Finite.mem_toFinset]
    intro σ
    refine Cut.close (x := fun i ↦ y i σ) (hy σ trivial)
      (by linarith [hg σ]) (rad_pos K).le (fun i ↦ ?_) le_rfl
    rw [abs_sub_comm]
    exact (norm_le_pi_norm _ σ).trans ((norm_le_pi_norm (y - _) i).trans hx)
  have hl : ENNReal.ofReal
      (exp (Fintype.card L * ∑ σ, (w σ + gaussianVol - 4 * exp (-g σ)))) ≤ volume b := by
    unfold b
    rw [wind_vol, Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (by intros; positivity)]
    exact Finset.prod_le_prod fun σ _ ↦ by
      simpa [Cut] using clipped_vol (hg σ) (exp_pos (w σ)) (hd σ)
  obtain ⟨hne,h⟩ := ((tiles K).power L).log_lower _ b hu _ hl
  exact ⟨_, hne, sub_le_iff_le_add.mpr h, fun _ hx ↦ hf.mem_toFinset.mp hx⟩

/-- Noise alphabet at log RMS w, with precision g per real coordinate. -/
structure Alphabet (w : ℝ) (g : Arch K → ℝ) (s : Finset (L → 𝓞 K)) : Prop where
  nonempty : s.Nonempty
  size : Fintype.card L * (vol K w - 5 * ∑ σ, exp (-g σ)) ≤ log s.card
  rms {x} : x ∈ s → ∀ σ, RMS (fun i ↦ har σ (x i)) (exp w)
  bound {x} : x ∈ s → ∀ σ i, |har σ (x i)| ≤ exp (w + g σ)

lemma Alphabet.rms_norm {w : ℝ} {g : Arch K → ℝ} {s : Finset (L → 𝓞 K)}
    (hs : Alphabet w g s) {x} (hx : x ∈ s) (σ : Arch K) :
    RMS (fun i ↦ σ (x i)) (exp w) := by
  refine ⟨(exp_pos _).le, ?_⟩
  simp only [norm_sq_har, ← Finset.sum_div, Finset.sum_add_distrib]
  have h (τ) := (hs.rms hx τ).bound
  simp only [Real.norm_eq_abs, sq_abs] at h
  linarith [h σ, h (star σ)]

lemma Alphabet.bound_norm {w : ℝ} {g : Arch K → ℝ} {s : Finset (L → 𝓞 K)}
    (hs : Alphabet w g s) {x} (hx : x ∈ s) (σ : Arch K) (hg : g (star σ) = g σ) (i) :
    ‖σ (x i)‖ ≤ exp (w + g σ) :=
  norm_le_har (hs.bound hx σ i) (hg ▸ hs.bound hx (star σ) i)

variable {q : ℕ} [NeZero q]

/-- Canonical residue lifts. -/
def digits (b : L → ZMod q) (i : L) : 𝓞 K := (b i).val

/-- Read residue coordinates. -/
def reads (ρ : 𝓞 K →+* ZMod q) : (L → 𝓞 K) →+ (L → ZMod q) where
  toFun x i := ρ (x i)
  map_zero' := by funext; simp
  map_add' := by intros; funext; simp

omit [NumberField K] [Fintype L] in
lemma reads_digits (ρ : 𝓞 K →+* ZMod q) (b : L → ZMod q) :
    reads ρ (digits b) = b := by
  funext i
  simp [reads, digits]

omit [NumberField K] [Fintype L] in
lemma digits_bound (b : L → ZMod q) (σ : Arch K) (i : L) :
    |har σ (digits b i)| ≤ q := by
  have h (n : ℕ) : |har σ n| = n := by simp [har_def, hart_def]
  rw [digits, h]
  exact_mod_cast (b i).val_lt.le

private lemma pay {w g r : ℝ} (hg : 0 ≤ g)
    (hr : 2*r ≤ exp (w-g)) :
    exp (w - exp (-g)) + r ≤ exp w := by
  have h : exp (-(exp (-g))) ≤ 1 - exp (-g) / 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
    have h1 := exp_le_one_iff.mpr (neg_nonpos.mpr hg)
    nlinarith [Real.add_one_le_exp (exp (-g)), exp_pos (-g)]
  rw [sub_eq_add_neg, exp_add]
  rw [sub_eq_add_neg, exp_add] at hr
  nlinarith [mul_le_mul_of_nonneg_left h (exp_pos w).le]

theorem exists_alphabet (ρ : 𝓞 K →+* ZMod q) (w : ℝ) (g : Arch K → ℝ)
    (hg : ∀ σ, 10 ≤ g σ) (hd : ∀ σ, spanN (g σ) ∣ Fintype.card L)
    (hw : ∀ σ, 2 * (rad K + q) ≤ exp (w - g σ)) :
    ∃ s : Finset (L → 𝓞 K), Alphabet w g s ∧ Balanced (fun x : s ↦ reads ρ x.val) := by
  classical
  obtain ⟨s, hn, hs, hc⟩ := raw (fun σ ↦ w - exp (-g σ)) g hg hd
  obtain ⟨t, ht, hb, ha⟩ := balance (reads ρ) digits (reads_digits ρ) s
  have hcut (x) (hx : x ∈ t) (σ) : Cut (fun i ↦ har σ (x i)) (exp w) (g σ) := by
    obtain ⟨y, hy, b, rfl⟩ := ha x hx
    have h0 : 0 ≤ g σ := by linarith [hg σ]
    refine (hc y hy σ).close h0 (Nat.cast_nonneg q) (fun i ↦ ?_) ?_
    · simpa using digits_bound b σ i
    · rw [add_assoc]
      exact pay h0 (hw σ)
  refine ⟨t, ⟨Finset.card_pos.mp (hn.card_pos.trans_le ht), ?_,
    fun hx σ ↦ (hcut _ hx σ).1,
    fun hx σ i ↦ by rw [exp_add]; exact (hcut _ hx σ).2 i⟩, hb⟩
  refine le_trans ?_ (hs.trans (Real.log_le_log (by exact_mod_cast hn.card_pos) (by exact_mod_cast ht)))
  simp only [vol, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Embeddings.card, nsmul_eq_mul, ← Finset.mul_sum]
  exact le_of_eq (by ring)

end OAI.NumberTheory.RankCircuits.HR
