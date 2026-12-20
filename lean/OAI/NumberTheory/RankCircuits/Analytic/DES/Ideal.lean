module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Trace
public import OAI.NumberTheory.RankCircuits.Analytic.DES.Master

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Zeta Tally

private lemma log_error {a b : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) :
    log a - log b ≤ 2 * |a-b| := by
  rw [← log_div (by cash) (by cash)]
  apply (log_le_sub_one_of_pos (by cash)).trans
  cash

lemma ph_error {a b j : ℝ} {z : ℂ} (hp : 0 < z.re) (hq : z.re < 1)
    (hb : 1 ≤ b) (hj : 2 ≤ j) (h : |a-b| ≤ exp (-3*j)) :
    ‖ph a⁻¹ z - ph b⁻¹ z‖ ≤ 8 * exp (-3*j/2) * √‖z‖ := by
  have sm := short_exp hj
  have ha : 1/2 ≤ a := by cash
  let t := log b⁻¹
  let u := log b - log a
  have ht : t ≤ 0 := log_nonpos (by cash) (by cash)
  have hu : |u| ≤ 2 * exp (-3*j) := by cash [log_error ha (by cash : 1/2 ≤ b), log_error (by cash : 1/2 ≤ b) ha]
  have cl : min 1 (|u| * ‖z‖) ≤ 2 * exp (-3*j/2) * √‖z‖ := by
    have e : exp (-3*j) = exp (-3*j/2) ^ 2 := by rw [sq,← exp_add,add_halves]
    cash only [hu,e,norm_nonneg z,exp_pos (-3*j/2)]

  rw [ph, ph, show log a⁻¹ = t+u by dsimp [t,u]; rw [log_inv,log_inv]; cash,
    ← phase_eq,← phase_eq]
  apply (phase_sub z hp.le hq.le t u (by cash)).trans
  have := exp_le_one_iff.mpr (show t*z.re ≤ 0 by cash)
  cash [exp_pos (t*z.re),norm_nonneg z]

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {D i j : ℝ} {A B : Band}

lemma flash_error (hj : 2 ≤ j) (h : Close B j) (w : Spectrum K) :
    ‖flash B (1-w.z) - flash refBand (1-w.z)‖ ≤ 16 * exp (-3*j/2) * √w.h := by
  have hh : ‖1-w.z‖ ≤ w.h := (norm_sub_le ..).trans (by rw [norm_one]; exact le_rfl)
  have hs := (reflect K w).strip
  rw [reflect_z] at hs
  rw [flash,flash, sub_sub_sub_comm]
  apply (norm_sub_le ..).trans
  apply (add_le_add (ph_error hs.1 hs.2 le_rfl hj h.1)
    (ph_error hs.1 hs.2 (by cash) hj h.2)).trans
  cash [sqrt_le_sqrt hh, exp_pos (-3*j/2)]

lemma toll_error (s : Shelf D A) (hi : 0 ≤ i) (hj : 2 ≤ j) (hr : i ≤ j ∨ RH K)
    (h : Close B j) (w : Spectrum K) :
    ‖toll A B w.z * carrier w.z (j-i) - toll A refBand w.z * carrier w.z (j-i)‖ ≤
      (w.mass * √w.h) * (32 * D * exp (-j)) := by
  rw [← sub_mul,toll,toll,← mul_sub,norm_mul,norm_mul,norm_mul,norm_coin,norm_carrier]
  have car : (j-i)*(w.z.re-1/2) ≤ j/2 := by
    rcases hr with r|r
    · cash [w.strip.2]
    · rw [r w]; cash
  rw [show -j = -3*j/2+j/2 by cash,exp_add]
  have := w.mass_pos
  have hD : 0 < D := by cash [s.large]
  calc
    _ ≤ w.mass * (2*D) * (16 * exp (-3*j/2) * √w.h) * exp (j/2) := by
      gcongr
      · exact s.norm_flash w.strip.1 w.strip.2
      · exact flash_error K hj h w
    _ = _ := by cash

lemma kernel_small (D ε : ℝ) (he : 0 < ε) :
    ∃ R : ℝ, ∀ {A B : Band} {i j : ℝ}, Shelf D A → 0 ≤ i → R ≤ j →
      (i ≤ j ∨ RH K) → Close B j →
      |kernel K A B i j - kernel K A refBand i j| ≤ ε := by
  let c := ∑' w : Spectrum K, w.mass * √w.h
  have t := (tendsto_exp_neg_atTop_nhds_zero.const_mul (32*D)).const_mul c
  rw [mul_zero,mul_zero] at t
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and (t.eventually (ge_mem_nhds he)))
  refine ⟨R, ?_⟩
  intro A B i j s hi hj r h
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub]
  refine le_trans ?_ (hR _ hj).2
  exact ((kernel_sum K A B i j).sub (kernel_sum K A refBand i j)).norm_le_of_bounded
    ((summable_sqrt K).hasSum.mul_right _) (toll_error K s hi (hR _ hj).1 r h)

def exactBand (A : Band) (i : ℝ) := if i = 0 then A else refBand

lemma Shelf.exactBand (s : Shelf D A) (i : ℝ) : Shelf D (exactBand A i) := by
  unfold DES.exactBand
  split
  · exact s
  · exact shelf_ref s.large

def ping (A : Band) (i j : ℝ) :=
  kernel K (exactBand A i) (exactBand A j) i j

lemma swap_to_ping (L : Type) [Field L] [NumberField L] (D ε : ℝ)
    (hd : 10 ≤ D) (he : 0 < ε) :
    ∃ R : ℝ, ∀ {t b}, Gaps R t → (t.card ≤ 1 ∨ RH K) → Shapes D t b →
      ∀ {i j}, (i,j) ∈ pairs (insert 0 t) →
      |traceDue K L (b i) (b j) i j - ping K (b 0) i j| ≤ ε := by
  obtain ⟨R,hR⟩ := trace_small K L D (ε/3) hd (by cash)
  obtain ⟨S,hS⟩ := kernel_small K D (ε/3) (by cash)
  refine ⟨max R S,?_⟩
  intro t b g r s i j pair
  obtain ⟨hi,hj,lt⟩ := mem_pairs.mp pair
  simp only at hi hj lt
  have jh := g.next hi hj lt
  have h1 := hR (s.shelf i hi) (s.shelf j hj) (g.nn hi)
    ((le_max_left ..).trans (g.gap _ hi _ jh lt))
  have h2 := hS (s.shelf i hi) (g.nn hi) ((le_max_right ..).trans (g.le jh))
    (.inl lt.le) (s.close _ jh)

  unfold ping exactBand
  rw [ite_eq_right (g.pos _ jh).ne']
  split
  · subst i; cash
  rename_i ne
  have ih := (Finset.mem_insert.mp hi).resolve_left ne
  have rh := r.resolve_left fun c => lt.ne (Finset.card_le_one.mp c i ih j jh)
  have h3 := hS (shelf_ref hd) (g.nn hj) ((le_max_right ..).trans (g.le ih))
    (.inr rh) (s.close _ ih)
  rw [kernel_symm K _ (b i),kernel_symm K refBand refBand] at h3
  cash

attribute [local instance] ratGal

def ideal (A : Band) (a : ℝ → ℝ) (i j : ℝ) :=
  blend (a i * a j) (ping ℚ A i j) (ping K A i j)

omit [IsGalois ℚ K] in
lemma blend_trace (b : ℝ → Band) (a : ℝ → ℝ) (i j : ℝ) :
    preScaled K b a i j =
      blend (a i * a j)
        (traceDue ℚ K (b i) (b j) i j) (traceDue K K (b i) (b j) i j) := by
  unfold preScaled shifted pre blend traceDue
  cash

variable {K}
variable {t : Finset ℝ}

private lemma charge_eta {m : ℝ → ℕ} {M η : ℝ} (hm : Stock M t m) (he : 0 < η)
    {r s : ℝ → ℝ → ℝ}
    (h : ∀ {i j}, (i,j) ∈ pairs (insert 0 t) → r i j - s i j ≤ η / (1 + M^2)) :
    payPairs t (amp m) r ≤ payPairs t (amp m) s + η := by
  have pc := pairs_cost (insert 0 t) (amp m) (fun i _ => amp_nn m i)
  have hn := Finset.sum_nonneg (s := insert 0 t) (fun i _ => amp_nn m i)
  rw [← sub_le_iff_le_add']
  apply le_trans (b := (∑ p ∈ pairs (insert 0 t), amp m p.1 * amp m p.2) * (η / (1+M^2)))
  · unfold payPairs
    focus_sum +ae
    rintro ⟨i,j⟩ hp
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (h hp) (mul_nonneg (amp_nn m i) (amp_nn m j))
  rw [← mul_div_assoc,div_le_iff₀ (by cash)]
  rw [mul_comm η]
  apply mul_le_mul_of_nonneg_right (pc.trans _) he.le
  cash [hm.limit]

def ReadyRH (K : Type) [Field K] [NumberField K] (t : Finset ℝ) :=
  t.card ≤ 1 ∨ (RH ℚ ∧ RH K)

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

def Tested (P : Setup F S) (ι : K →+* F) (D C η : ℝ) (t : Finset ℝ)
    (m : ℕ) (f : ℝ → ℝ) (w : ℝ) :=
  ∀ A, Shelf D A →
    ∀ z : Batch P K, z.Cube w → z.Tagged ι A m →
    ∀ a, (∀ i ∈ insert 0 t, Hue K (a i)) →
      0 ≤ d K * z.excess A m + C * dev w z * energyFee t f +
        payPairs t f (ideal K A a) + η

variable [Laws P] [Rebates P] [Harvest P] [Spectrum.WAPI]

theorem ideal_master {ι : K →+* F} (coarse : Coarse P ι)
    (D M η : ℝ) (hd : 10 ≤ D) (hm : 0 ≤ M) (he : 0 < η) :
    ∃ C L : ℝ, 0 ≤ C ∧ 1 ≤ L ∧
    ∀ {t m}, Gaps L t → ReadyRH K t → Stock M t m →
      ∀ᶠ w in atTop, Tested P ι D C η t (m 0) (amp m) w := by
  obtain ⟨C,L,hc,hl,H⟩ := master coarse D M hd hm
  let ε := η / (1+M^2) / 3
  have ep : 0 < ε := by cash
  obtain ⟨R,hR⟩ := swap_to_ping ℚ K D ε hd ep
  obtain ⟨T,hT⟩ := swap_to_ping K K D ε hd ep
  refine ⟨C,max L (max R T),hc,by cash,?_⟩

  intro t m g r s
  filter_upwards [H (g.mono (le_max_left ..)) s] with w h A shelf z cube tag a hue
  obtain ⟨b,rfl,sh,k⟩ := h A shelf z cube tag
  rw [add_assoc]
  refine (k a hue).trans (add_le_add le_rfl (charge_eta s he ?_))
  intro i j hp
  have h1 := hR (g.mono (by cash)) (Or.imp_right And.left r) sh hp
  have h2 := hT (g.mono (by cash)) (Or.imp_right And.right r) sh hp
  obtain ⟨hi,hj,_⟩ := mem_pairs.mp hp
  have ab : |a i * a j| ≤ 1 := by cash only [(hue i hi).abs,(hue j hj).abs]
  rw [blend_trace,ideal]
  cash only [h1,h2,ab,ep] unfold [blend]

end OAI.NumberTheory.RankCircuits.DES
