module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Fade
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Zeta
open scoped Topology

/-- Low diagonal. -/
def down (K : Type) [Field K] [NumberField K] (A : Band) (m : ℕ) :=
  (m : ℝ)^2 * kernel K A A 0 0 / 2

/-- Analytic shadow of Fade (static). -/
structure Shadow (K : Type) [Field K] [NumberField K] (D : ℝ) (A : Band) (m : ℕ) (H : ℝ)
    : Prop where
  shelf : Shelf D A
  low : 0 < m
  law : ∀ M η : ℝ, 0 ≤ M → 0 < η →
    ∃ C L : ℝ, 0 ≤ C ∧ 1 ≤ L ∧
    ∀ {t f}, Gaps L t → ReadyRH K t → Amount M t m f →
    ∀ a, (∀ i ∈ insert 0 t, Hue K (a i)) →
      0 ≤ down K A m + H + C * energyFee t f + payPairs t f (ideal K A a) + η

variable {D : ℝ} {A B : Band}

def envelope (K : Type) [Field K] [NumberField K] (D : ℝ) :=
  (∑' w : Spectrum K, w.mass) * (2*D)^2

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

lemma envelope_bound (s : Shelf D A) (r : Shelf D B) {i j : ℝ} (h : i = j ∨ RH K) :
    |kernel K A B i j| ≤ envelope K D := by
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  refine (kernel_sum K A B i j).norm_le_of_bounded ((summable_mass K).hasSum.mul_right _) ?_
  intro w
  have e : (j-i)*(w.z.re-1/2) = 0 := h.elim (fun g => by cash) (fun g => by rw [g w]; cash)
  rw [norm_mul,norm_carrier,e,exp_zero,mul_one]
  exact norm_toll K s r w

lemma down_bound (s : Shelf D A) (m : ℕ) :
    |down K A m| ≤ (m : ℝ)^2 * envelope K D / 2 := by
  cash [envelope_bound K s s (Or.inl (rfl : (0:ℝ) = 0))] unfold [down]

structure Settle (D : ℝ) (x : ℕ → Band) (A : Band) : Prop where
  shelf : ∀ n, Shelf D (x n)
  left : Tendsto (fun n => (x n).a) atTop (𝓝 A.a)
  right : Tendsto (fun n => (x n).b) atTop (𝓝 A.b)

variable {x y : ℕ → Band}

lemma Settle.light (p : Settle D x A) (z : ℂ) :
    Tendsto (fun n => flash (x n) z) atTop (𝓝 (flash A z)) :=
  ((((p.left.inv₀ A.pos.ne').log (up A).ne').ofReal.mul_const z).cexp).sub
    ((((p.right.inv₀ A.pos'.ne').log (vp A).ne').ofReal.mul_const z).cexp)

lemma settle_kernel (p : Settle D x A) (q : Settle D y B) (i j : ℝ) :
    Tendsto (fun n => kernel K (x n) (y n) i j) atTop (𝓝 (kernel K A B i j)) := by
  suffices h : Tendsto (fun n => (kernel K (x n) (y n) i j : ℂ)) atTop
      (𝓝 (kernel K A B i j : ℂ)) from (Complex.continuous_re.tendsto _).comp h
  rw [← (kernel_sum K A B i j).tsum_eq]
  refine Tendsto.congr (fun n => (kernel_sum K (x n) (y n) i j).tsum_eq) ?_
  apply tendsto_tsum_of_dominated_convergence
    (((summable_mass K).mul_right ((2*D)^2)).mul_right (exp |j-i|))
  · intro w
    exact (((p.light _).const_mul _).mul (q.light _)).mul_const _
  · refine Eventually.of_forall (fun n w => ?_)
    rw [norm_mul,norm_carrier]
    have := w.mass_pos
    gcongr
    · exact norm_toll K (p.shelf n) (q.shelf n) w
    · cash [w.strip.1,w.strip.2]

lemma Settle.above (p : Settle D x A) (i) :
    Settle D (fun n => exactBand (x n) i) (exactBand A i) := by
  unfold exactBand
  by_cases h : i=0
  · simpa [h] using p
  · simp only [ite_eq_right h]
    exact ⟨fun n => shelf_ref (p.shelf n).large,tendsto_const_nhds,tendsto_const_nhds⟩

attribute [local instance] ratGal

lemma settle_bill (p : Settle D x A) (t f a) :
    Tendsto (fun n => payPairs t f (ideal K (x n) a)) atTop (𝓝 (payPairs t f (ideal K A a))) := by
  apply tendsto_finsetSum
  intro pair _
  apply Tendsto.const_mul
  exact ((settle_kernel K (p.above _) (p.above _) _ _).const_mul _).add
    ((settle_kernel ℚ (p.above _) (p.above _) _ _).const_mul _)

lemma settle_subseq (s : ∀ n, Shelf D (x n)) :
    ∃ (A : Band) (k : ℕ → ℕ), Shelf D A ∧ StrictMono k ∧ Settle D (x ∘ k) A := by
  have compact : IsCompact (Set.Icc D⁻¹ D ×ˢ Set.Icc D⁻¹ D) := isCompact_Icc.prod isCompact_Icc
  have sub (n) : ((x n).a,(x n).b) ∈ Set.Icc D⁻¹ D ×ˢ Set.Icc D⁻¹ D :=
    ⟨⟨(s n).lo,(x n).lt.le.trans (s n).hi⟩,⟨(s n).lo.trans (x n).lt.le,(s n).hi⟩⟩
  obtain ⟨⟨a,b⟩,⟨⟨al,_⟩,⟨_,br⟩⟩,k,hk,lim⟩ := compact.tendsto_subseq sub
  have l : Tendsto (fun n => (x (k n)).a) atTop (𝓝 a) := (continuous_fst.tendsto _).comp lim
  have r : Tendsto (fun n => (x (k n)).b) atTop (𝓝 b) := (continuous_snd.tendsto _).comp lim
  have gap : D⁻¹ ≤ b-a := ge_of_tendsto' (r.sub l) (fun n => (s _).gap)
  have ratio := le_of_tendsto_of_tendsto' r (l.const_mul 2) (fun n => (s _).ratio)
  have hd := (s 0).large
  change D⁻¹ ≤ a at al
  exact ⟨⟨a,b,by cash,by cash⟩,k,⟨hd,al,br,gap,ratio⟩,hk,⟨fun n => s _,l,r⟩⟩

lemma energy_nn {t : Finset ℝ} {L : ℝ} (g : Gaps L t) (f : ℝ → ℝ) :
    0 ≤ energyFee t f :=
  Finset.sum_nonneg (fun i hi => mul_nonneg (sq_nonneg _) (g.pos i hi).le)

variable {K}
variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}
    {ι : K →+* F} {m : ℕ} {H V : ℝ}

theorem Fade.project (h : Fade P ι) (low : 0 < m)
    (freq : ∃ᶠ w in atTop, ∃ (A : Band) (z : Batch P K), Shelf D A ∧ z.Cube w ∧
      z.Tagged ι A m ∧ d K * z.excess A m ≤ down K A m + H ∧ dev w z ≤ V) :
    ∃ A, Shadow K D A m H := by
  obtain ⟨w,wide,hw⟩ := exists_seq_forall_of_frequently freq
  choose x z shelf cube tag upper bounded using hw
  obtain ⟨A,k,s,hk,settle⟩ := settle_subseq shelf
  have hv := (dev_ge _ _).trans (bounded 0)
  refine ⟨A,s,low,?_⟩
  intro M η hm he
  obtain ⟨C,L,hc,hl,test⟩ := h D M η s.large hm he
  refine ⟨C*V,L,by cash,hl,?_⟩
  intro t f g r amt a hue
  have dlim : Tendsto (fun n => down K (x (k n)) m) atTop (𝓝 (down K A m)) :=
    ((settle_kernel K settle settle 0 0).const_mul _).div_const _
  apply ge_of_tendsto ((((dlim.add_const H).add_const _).add
    (settle_bill K settle t f a)).add_const η)
  filter_upwards [(wide.comp hk.tendsto_atTop).eventually (test g r amt)] with n ok
  refine (ok _ (shelf (k n)) _ (cube _) (tag _) a hue).trans
    (add_le_add (add_le_add (add_le_add (upper _) ?_) le_rfl) le_rfl)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bounded _) hc) (energy_nn g f)

omit [IsGalois ℚ K] in
lemma Fade.baseline (h : Fade P ι) (low : 0 < m) (hd : 10 ≤ D) :
    ∀ᶠ w in atTop, ∀ A (z : Batch P K), Shelf D A → z.Cube w → z.Tagged ι A m →
      -1 ≤ d K * z.excess A m := by
  obtain ⟨C,L,_,_,test⟩ := h D m 1 hd (Nat.cast_nonneg _) zero_lt_one
  have g : Gaps L ∅ := ⟨by simp,by simp⟩
  have amt : Amount m ∅ m (fun _ => m) := ⟨low,rfl,by simp,by simp⟩
  filter_upwards [test g (Or.inl (by simp)) amt] with w ok A z s cube tag
  have u := ok A s z cube tag (fun _ => 1) (fun _ _ => hue_one K)
  simpa [energyFee,payPairs,pairs, Finset.filter_singleton, ← neg_le_iff_add_nonneg] using u

theorem Fade.close [IsTotallyComplex K] (h : Fade P ι)
    (resolve : ∀ D A m H, Shadow K D A m H → 0 ≤ H) :
    Calibrated P ι := by
  intro m δ B ε low dp ep
  let D := max 10 (max δ⁻¹ (2*B))
  have hd : 10 ≤ D := le_max_left ..
  by_contra bad
  have fr := (not_eventually.mp bad).and_eventually (h.baseline low hd)
  let H := -(d K * ε)
  let V := ((m:ℝ)^2 * envelope K D / 2 + 1) / (d K * ε)
  have dg := d_pos K
  suffices sh : ∃ A, Shadow K D A m H by
    obtain ⟨A,k⟩ := sh
    cash [resolve D A m H k]
  apply h.project low (V := V)
  apply fr.mono
  rintro w ⟨bad',base⟩
  push Not at bad'
  obtain ⟨A,lo,hi,ratio,gap,z,cube,tag,lt⟩ := bad'
  have s : Shelf D A := ⟨hd, by cash, by cash, by cash, ratio⟩
  change z.excess A m < _ - ε * dev w z at lt
  have lim : d K * z.excess A m ≤ down K A m - d K * ε * dev w z := by
    rw [down,diagonal K A ratio]
    cash
  exact ⟨A,z,s,cube,tag,by cash [dev_ge w z],
    (le_div_iff₀ (mul_pos dg ep)).mpr (by cash [down_bound K s m,base A z s cube tag])⟩

lemma shelf_high {i : ℝ} (hi : 2 ≤ i) (h : Close A i) :
    Shelf (10 * exp i) (shift A i) := by
  have ep : 1 ≤ exp i := one_le_exp_iff.mpr (by cash)
  have s := h.shelf hi (le_refl 10)
  refine ⟨by cash, ?_, ?_, ?_, s.shift_ratio i⟩
  · rw [shift_a]; cash [s.lo]
  · rw [shift_b]; cash [s.hi]
  · rw [shift_a,shift_b]; cash [s.gap]

omit [IsGalois ℚ K] in
lemma supplied_dev (z : Batch P K) {w T : ℝ} (w0 : 0 ≤ w)
    (r : A.b ≤ 2*A.a) (cube : z.Cube w) (tag : z.Tagged ι A m)
    (lo : baseW K w - m*A.ell - 1 ≤ z.e)
    (ht : 0 ≤ T) (cap : Caps P ι m T) :
    dev w z ≤ 2 + m + d K * (T + |rdLog K|) := by
  have radius := cap.cube z A r tag w cube
  change z.e ≤ d K * _ - _ at radius
  have lg : A.ell ≤ 1 := by
    apply (log_le_sub_one_of_pos (div_pos A.pos' A.pos)).trans
    cash [A.pos]
  have e : exp (-w) ≤ 1 := exp_le_one_iff.mpr (by cash)
  cash [A.ell_pos,d_pos K,T*exp (-w)-T,d K * T,d K * |rdLog K|] unfold [dev,baseW]

lemma high_amt {i : ℝ} (hi : 10 ≤ i) : 2*exp (-i/10) ≤ 1 := by
  rw [neg_div,exp_neg]
  cash [add_one_le_exp (i/10)]

theorem Fade.shadow [Laws P] [Rebates P] (h : Fade P ι) (coarse : Coarse P ι) :
    ∃ D A m H, Shadow K D A m H := by
  obtain ⟨C,L,_,l,item⟩ := items coarse
  let i := max 10 L
  have hi : L ≤ i := le_max_right ..
  obtain ⟨n,_,good,_⟩ := interpolate_one (by cash : 0 < i) ⟨high_amt (le_max_left ..),le_rfl⟩
  let m := n false
  have dy : Dyad i m := good false
  let D := 10 * exp i
  let H := d K * (C * m^2 * exp (-i) * i) + (m:ℝ)^2 * envelope K D / 2
  obtain ⟨T,ht,cap⟩ := caps P ι m
  let V := 2 + m + d K * (T + |rdLog K|)
  suffices sh : ∃ A, Shadow K D A m H from ⟨D, sh.imp (fun _ k => ⟨m,H,k⟩)⟩
  apply h.project dy.pos (V := V)
  have width : Tendsto (fun w : ℝ => w-i) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  apply Eventually.frequently
  filter_upwards [width.eventually (item i hi m dy),eventually_ge_atTop 0] with w supplied hw

  obtain ⟨A,z,close,cube,tag,lo,up⟩ := supplied
  rw [sub_add_cancel] at cube lo
  have s : Shelf D (shift A i) := shelf_high (l.trans hi) close
  exact ⟨_,z,s,cube,tag,by cash [d_pos K,down_bound K s m],
    supplied_dev z hw s.ratio cube tag (by cash [exp_le_one_iff.mpr (show -i ≤ 0 by cash)]) ht cap⟩

end OAI.NumberTheory.RankCircuits.DES
