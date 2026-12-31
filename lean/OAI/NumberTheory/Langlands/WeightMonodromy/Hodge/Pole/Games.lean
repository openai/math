module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Volley
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Fire
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Avoid

/-!
# Finishing the Padé games

We fit the templates to volley plans, project and apply the clash.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open Filter ArithmeticGeometry.Langlands.FF ArithmeticGeometry.Langlands.Sen.CC

lemma slow_diagonal {r : Run} {J k : ℕ} {n : ℕ → ℕ} (hr : r.IsW J k n)
    {P : ℕ → Stage → Prop}
    (h : ∀ᶠ a : ℕ in atTop, ∀ᶠ s in large (J*k*a), P a s) :
    ∀ᶠ i in r.u.f, P (n i) (r.s i) := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp h
  choose! f hf using fun a ha => large_iff.mp (hu a ha)
  filter_upwards [hr.n_top.eventually (eventually_ge_atTop u), hr.m_large f]
    with i hi hfi using hf _ hi _ hfi (hr.b i)

lemma exists_nonzero {X R : Type} [Zero R] {M : Matrix X X R} (h : M ≠ 0) :
    ∃ i j, M i j ≠ 0 := by
  by_contra! hz
  exact h (Matrix.ext hz)

variable {p : ℕ} [Fact p.Prime] {a : Arsenal} {B : Blocks p}

section

variable [Theory] [WittData] [Theta] [TLaws] [SceneAPI] {b : Band p} {F : Frame b B.X}

public theorem failureW (E : Extraction p) (m : Movement F (ρQ B))
    [ClashAPI a (trialRules p)] (h : TestedW a B) : ¬ TemplatesW F := by
  rintro ⟨k,hk,hT⟩
  let J := k+11
  have hJ : 10 < J := by unfold J; omega
  obtain ⟨r,n,hr,ha⟩ := h J k hJ hk
  have hk' : 0 < k := by omega
  have hJ' : 0 < J := by omega
  apply ClashAPI.w (r := trialRules p) B r ha hr.kx ((J*k : ℝ)⁻¹) (by positivity)
  intro ε hε
  suffices key : ∀ᶠ i in r.u.f,
      feeY (r.s i) = (k-1)*n i*(r.s i).m → (r.s i).kx = (r.s i).ky →
      (trialRules p).ChallengeW B (r.s i) ε (J*k : ℝ)⁻¹ from
    key.mono fun i hi => hi (hr.ky i) (hr.kx i)
  apply slow_diagonal (P := fun t s => feeY s = (k-1)*t*s.m → s.kx = s.ky →
    (trialRules p).ChallengeW B s ε (J*k : ℝ)⁻¹) hr
  filter_upwards [hT] with t ht
  obtain ⟨P,R,hP,hR,hp,hr',hw,hv⟩ := ht
  obtain ⟨i,j,hn⟩ := exists_nonzero hr'
  let c : Column := ⟨k*t,0,0⟩
  have hord : (k*t)*J ≤ (k*t+t+1)*(J-1) := by
    rw [show J-1 = k+10 by rfl]
    unfold J
    nlinarith only [Nat.zero_le k, Nat.zero_le t]
  have hplan : Plan F (J*k*t) ((k-1)*t) J t (fun _ => c) P R () := by
    have hk1 : 1 ≤ k := hk.le
    refine ⟨by omega, ?_, ?_,
      fun _ => ⟨_, hP, (show J*k*t = k*t*J by ring).trans_le hord⟩,
      fun _ => ⟨_, hR, hord⟩, ?_, fun _ => ?_, fun ⟨⟩ h => (h rfl).elim⟩
    · simpa [hk1] using hw
    · simpa [hk1] using hv
    · simp only [Column.price, c, zero_add]
      push_cast [hk1, hJ']
      exact le_of_eq (by ring)
    · simp only [c, Nat.cast_zero, add_zero, Nat.cast_mul]
      linarith only [hv]
  filter_upwards [fire E m hplan hp hn hε, large_b (J*k*t)] with s hfire hb hy hxy
  have hwid : Widget s 0 c (1 : AinfC p) := by
    simpa [Widget, c, Column.fee] using Rep.one (p := p) (s := s) (a := .terminal)
  obtain ⟨V⟩ := hfire hy (t*s.m) (by simp) 0 (Nat.zero_le _) _ (fun _ => hwid)
  apply challengeW V
  · rw [hb]
    push_cast
    rw [mul_assoc ((J : ℝ)*k), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  · rw [hxy]
    apply Nat.le_of_add_le_add_right (b := feeY s)
    rw [add_comm s.ky, Nat.sub_add_cancel s.ky_lt.le, hb, hy, ←add_mul]
    simp only [← one_add_mul, Nat.add_sub_of_le hk.le]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hJ'))

end

/-- Quadratic offsets: n drops by 2 per column while J increases by 2,
v chosen to make the price trough quadratic about the experiment index. -/
lemma polygon (l M L : ℕ) (hl : l ≤ M) :
    ∃ (C : Fin L → Column) (J : Fin L → ℕ),
      (∀ i, M ≤ (C i).n ∧ Even (C i).n ∧ (C i).r = (C i).n - l) ∧
      (∀ a, 2 ≤ J a ∧ ∀ i, (C i).n < J a) ∧
      ∀ a i, i ≠ a → (C a).price (J a) < (C i).price (J a) := by
  let n (i : Fin L) := 2*(M+L-i.val)
  let J₀ := 2*(M+L)+2
  let J (i : Fin L) := J₀ + 2*i.val
  let C (i : Fin L) : Column := ⟨n i, n i - l, 2*i.val*(J₀+i.val)⟩
  have hn (i) : M ≤ n i := by unfold n; omega
  refine ⟨C, J, fun i => ⟨hn i, even_two_mul _, rfl⟩,
    fun a => ⟨by unfold J J₀; omega, fun i => ?_⟩, fun a i hne => ?_⟩
  · change n i < _
    unfold n J J₀; omega
  have heq :
      ((C i).price (J a) : ℤ) = (C a).price (J a) + 2*((i.val : ℤ)-a.val)^2 := by
    have h₁ (i : Fin L) : i.val ≤ M+L := by omega
    have h₂ : 1 ≤ J a := by unfold J J₀; omega
    have h₃ (i) : l ≤ n i := hl.trans (hn i)
    simp only [Column.price, C]
    push_cast [h₃, h₂]
    unfold n J
    push_cast [h₁]
    ring
  have hdiff : (i.val : ℤ) - a.val ≠ 0 := by
    rw [sub_ne_zero, Ne, Int.ofNat_inj]
    exact Fin.val_ne_of_ne hne
  rw [← Int.ofNat_lt, heq]
  exact lt_add_of_pos_right _ (by positivity)

/-- Several simultaneous volleys beat the cost of x suffixes. -/
lemma many {K l c L : ℕ} {g : ℝ} (hg : 0 < g) (hu : g ≤ 1) (hK : l+c < K)
    (hL : 1 + B.r * B.s * (l+c : ℝ) ≤ L * (g/2))
    {r : Run} (hr : r.IsE c l K) :
    ∀ᶠ i in r.u.f, let s := r.s i
      feeY s = l*s.m ∧ ∃ d : ℕ, d ≤ g*s.m ∧ d ≤ s.b ∧
        (K : ℝ)⁻¹ * s.b + B.r*B.s*(s.b - (s.kx : ℝ)) ≤ L * (d : ℝ) := by
  have hk : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  filter_upwards [(tendsto_natCast_atTop_atTop.comp r.m_top).eventually
    (eventually_ge_atTop (2/g))] with i hi
  intro s
  let d := ⌊g*s.m⌋₊
  have hd : d ≤ g*s.m := Nat.floor_le (by positivity)
  have hb : s.b = K*s.m := hr.b i
  have hl : l ≤ K := by omega
  refine ⟨?_, d, hd, ?_, ?_⟩
  · rw [feeY, hr.ky, hb, ←Nat.sub_mul, Nat.sub_sub_self hl]
  · rw [hb]
    apply le_trans _ (Nat.le_mul_of_pos_left s.m (by omega : 0 < K))
    exact_mod_cast hd.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hu)
  · have hx : (s.b : ℝ) - s.kx = (l+c : ℝ) * s.m := by
      rw [hb, hr.kx]
      push_cast [hl, show c ≤ K-l by omega]
      ring
    have hdl : g/2*s.m ≤ d := by
      have h' : 2 ≤ s.m * g := (div_le_iff₀ hg).mp hi
      have : g*s.m < d + 1 := Nat.lt_floor_add_one _
      linarith only [this, h']
    rw [hx, hb, Nat.cast_mul, ←mul_assoc, inv_mul_cancel₀ hk,
      ←mul_assoc _ (l+c : ℝ), ←add_mul]
    refine (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg s.m)).trans ?_
    rw [mul_assoc]
    gcongr

variable [Theory] [WittData] [Theta] [TLaws] [SceneAPI] {b : Band p} {F : Frame b B.X}

public theorem failureE (E : Extraction p) (m : Movement F (ρQ B))
    [ClashAPI a (trialRules p)] (h : TestedE a B) : ¬ TemplatesE F := by
  rintro ⟨l,M,h',hl,hlM,hh,P,R,hp,hR,hPw,hRw,hT⟩
  let g : ℝ := 1/h'
  have hg : 0 < g := by unfold g; positivity
  have hu : g ≤ 1 := one_div_le_one_div_of_le zero_lt_one (by exact_mod_cast hh)
    |>.trans (by simp)
  obtain ⟨c,-,hc⟩ := h
  obtain ⟨L,hL⟩ := exists_nat_gt ((1 + B.r*B.s*(l+c : ℝ))/(g/2))
  rw [div_lt_iff₀ (by positivity)] at hL
  obtain ⟨C,J,hC,hJ,hprice⟩ := polygon l M L hlM
  have high : ∀ᶠ K in atTop, l + c < K ∧ ∀ i, (C i).price (J i) + l + 1 ≤ K :=
    (eventually_gt_atTop _).and (eventually_all.mpr fun _ => eventually_ge_atTop _)
  obtain ⟨K,hK,hbud⟩ := high.exists
  have plan (i) : Plan F K l (J i) g C P R i := by
    have hj := (hJ i).1
    have ht (z) := hT _ (hC z).1 (hC z).2.1
    refine ⟨hj, hPw, (le_add_of_nonneg_right hg.le).trans hRw,
      fun z => ?_, fun z => ?_, ?_, fun z => ?_, fun z hz => ?_⟩
    · rw [(hC z).2.2]
      refine ⟨(C z).n+1+K, (ht z).2 _ (by omega), ?_⟩
      exact (Nat.le_mul_of_pos_right _ (by omega)).trans' (by omega)
    · rw [(hC z).2.2]
      refine ⟨_, (ht z).1, ?_⟩
      obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (hJ i |>.2 z)
      rw [show J i - 1 = (C z).n + v by omega, hv]
      linarith only [Nat.zero_le v]
    · exact (add_le_add le_rfl hu).trans (by exact_mod_cast hbud i)
    · rw [(hC z).2.2, Nat.cast_sub (hlM.trans (hC z).1)]
      change R.w.slope + g ≤ l at hRw
      linarith only [hRw]
    · exact (add_le_add le_rfl hu).trans (by exact_mod_cast hprice i z hz)
  obtain ⟨i,j,hn⟩ := exists_nonzero hR
  obtain ⟨r,hr,ha⟩ := hc l K hl hK
  have ht : Tendsto r.s r.u.f (large K) :=
    tendsto_inf.mpr ⟨tendsto_comap_iff.mpr r.m_top,
      tendsto_principal.mpr (Eventually.of_forall hr.b)⟩
  have hk : 0 < K := by omega
  apply ClashAPI.e (r := trialRules p) B r ha L (K : ℝ)⁻¹ (by positivity)
  intro ε hε
  filter_upwards [many hg hu hK hL.le hr,
    ht.eventually (eventually_all.mpr fun z => fire E m (plan z) hp hn hε),
    ht.eventually (eventually_all.mpr fun z => widget E K hε (C z))] with n hmany hf hw
  obtain ⟨hy,d,hd,hle,hwin⟩ := hmany
  choose W hw using hw
  exact challengeE (fun z => hf z hy d hd _ le_rfl W hw) _ hle hwin

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
