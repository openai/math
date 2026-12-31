module

public import OAI.NumberTheory.Langlands.Noise.Cloud
import OAI.NumberTheory.Langlands.Noise.Metric
import OAI.NumberTheory.Langlands.Noise.Spread
import OAI.NumberTheory.Langlands.Noise.Channel.Distance
import OAI.NumberTheory.Langlands.Noise.Channel.More
import OAI.NumberTheory.Langlands.Noise.Pad
import OAI.NumberTheory.Langlands.Noise.Mass
import OAI.Tactic.Langlands.Rapid.Gen.Rapid
import OAI.NumberTheory.Langlands.EN.CapBasic
import OAI.NumberTheory.Langlands.EN.PhysicalBasic

/-!
# Thermal palette theorem from clouds

Exact laws follow by integrating the channel states.
The quantitative forecasts of `Metric` are obtained by:
* TV and contraction for the move estimate;
* Window cycle for the shift estimate. At endpoints use list bounds and
  L² spreading by translations on the right, as in Paper 8 speed calibration.
-/

noncomputable section

open OAI.ArithmeticGeometry.Langlands

namespace OAI.NumberTheory.Langlands.Noise.Cloud

open EN Lab Probability.Langlands.Cov

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {S : Setup E K} {k D : ℕ} {C : Cloud S k D}
  {ι κ : Type} [Fintype ι] [Fintype κ]
  {G : Geo finiteKit}

local notation "A" => Word K k

variable (K k ι) in
lemma log_card : Real.log (Nat.card (ι → A)) = Fintype.card ι * mass K k := by
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ι), Nat.cast_pow, Real.log_pow]
  rfl

lemma width_le : right K k - left k ≤ mass K k := by
  have : 0 ≤ left k := by unfold left; positivity
  unfold right
  linarith [mass_nonneg K k]

lemma rate_stack (hG : Physical G) :
    √(rate G (stack ι A)) = √(Fintype.card ι) * speed G K k := by
  obtain ⟨_,h⟩ := hG.hasRate
  rw [speed, h, h, ← Real.sqrt_mul (by positivity), mul_left_comm]
  change √(_ * Real.log (Nat.card (ι → A))) = _
  rw [log_card]
  rfl

namespace Identities

variable [Channels] (hc : C.Identities) (hG : Physical G)

include hc hG

lemma continuous_both (l : ι → ℕ) : Continuous (Function.uncurry (C.leaf G l)) :=
  (Channel.laws hG).continuous.comp (Channel.continuous_additive.comp (hc.continuous l))

lemma continuous_leaf (l : ι → ℕ) (Q : Point ι) : Continuous (C.leaf G l Q) :=
  (hc.continuous_both hG l).comp (continuous_const.prodMk continuous_id)

private lemma reindex_leaf (l : ι → ℕ) (Q : Point ι) (t : ℝ) (e : ι ≃ κ) :
    push (reindexGate e) (C.leaf G l Q t) = C.leaf G (l ∘ e.symm) (Q.reindex e) t := by
  refine Channel.transport hG _ _ _ (reindexGate e).toEquiv (fun x y => ?_)
  unfold channel
  rw [Channel.additive_mass, Channel.additive_mass]
  exact hc.reindex l Q t e (y-x)

private lemma prod_leaf (l : ι → ℕ) (m : κ → ℕ) (Q : Point ι) (R : Point κ) (t : ℝ) :
    push sumGate (C.leaf G (Sum.elim l m) (Q.prod R) t) =
      C.leaf G l Q t ⊗ₑ C.leaf G m R t := by
  unfold leaf
  refine Eq.trans ?_ ((Channel.laws hG).prod _ _)
  refine Channel.transport hG _ _ _ sumGate.toEquiv (fun x y => ?_)
  simp only [Channel.prod_apply, FinLaw.prod_apply, channel, Channel.additive_mass]
  exact (hc.prod l m Q R t (y-x)).symm

private lemma mem (hw : left k < right K k) {Z} (hz : Stable (G := G) Z)
    (l : ι → ℕ) (Q : Point ι) :
    C.palette.profile G l Q ∈ Z _ :=
  Window.mem hw (hc.continuous_leaf hG _ _) (hz.convex _) (hz.closed _)
    (fun _ hx => hz.dilate _ hx)
    (fun t _ => (Channel.laws hG).stable hz (C.channel l Q t))

omit hG in
lemma palette_exact (hw : left k < right K k) : C.palette.Exact where
  prod hG _ _ _ _ l m Q R := by
    have := hG.cone
    exact (Window.push_eq hw (hc.continuous_leaf hG _ _) _).trans
      ((congrArg (window _ _) (funext (hc.prod_leaf hG l m Q R))).trans
        (Window.tensor hw (hc.continuous_leaf hG _ _) (hc.continuous_leaf hG _ _)))
  reindex hG _ _ _ _ l e Q := by
    have := hG.cone
    exact (Window.push_eq hw (hc.continuous_leaf hG _ _) _).trans
      (congrArg (window _ _) (funext (fun t => hc.reindex_leaf hG l Q t e)))
  even hG _ _ l Q := by
    have := hG.cone
    exact (Window.push_eq hw (hc.continuous_leaf hG l Q) _).trans
      (congrArg (window _ _) (funext (fun t => Channel.even hG _ (hc.even l Q t))))
  caps hG _ _ l Q := by
    have := hG.cone
    exact (Window.caps hw (hc.continuous_leaf hG l Q)
      (fun _ _ => Channel.caps hG _)).mono le_rfl width_le
  dist_zero hG ι _ l Q := by
    have := hG.cone
    rw [← Window.zero hw]
    apply (Window.dist_le hw (hc.continuous_leaf hG l Q) continuous_const
      (r := √(rate _ (stack ι A))) (fun t _ => (Channel.laws hG).dist_zero (C.channel l Q t))).trans
    apply (mul_le_mul_of_nonneg_right width_le (Real.sqrt_nonneg _)).trans_eq
    rw [rate_stack hG]; ring
  height W _ hG _ _ l Q := hc.mem hG hw (stable_height W) l Q
  continuous hG _ _ l := by
    have := hG.cone
    exact Window.continuous hw (hc.continuous_both hG l)
  mem hG _ hz _ _ l Q := hc.mem hG hw hz l Q
  lin_zero := hc.lin_zero
  lin_apply_zero := hc.lin_apply_zero
  corr_apply_zero := hc.corr_apply_zero

end Identities
end OAI.NumberTheory.Langlands.Noise.Cloud

namespace OAI.NumberTheory.Langlands.Noise.Palette

open EN Lab _root_.Filter

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {S : Setup E K} {k D : ℕ}

private def dry : Palette S k D := ⟨fun _ _ _ => 0, 0, 0⟩

private lemma exact_dry : (dry (S := S) (k := k) (D := D)).Exact where
  prod _ _ _ _ _ _ _ _ _ := (push_zero _ _).trans (zero_tens_zero ..).symm
  reindex _ _ _ _ _ _ _ _ := push_zero _ _
  even _ _ _ _ _ := push_zero _ _
  caps _ _ _ _ _ := (caps_zero ..).mono le_rfl (mass_nonneg ..)
  dist_zero _ _ _ _ _ := by
    apply (dist_self _).le.trans
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mass_nonneg ..) (Real.sqrt_nonneg _))
  height W _ _ _ _ _ _ := (stable_height W).zero _
  continuous _ _ _ _ := continuous_const
  mem _ _ hz _ _ _ _ := hz.zero _
  lin_zero _ := rfl
  lin_apply_zero _ := rfl
  corr_apply_zero _ _ _ := rfl

private lemma mono {P : Palette S k D} {m n} (h : P.Good n) (hm : m ≤ n) : P.Good m where
  toExact := h.toExact
  toClean := h.toClean
  scalar_warm := h.scalar_warm
  profile_warm hG _ _ _ hι := h.profile_warm hG (hι.trans hm)
  dist_est hG _ _ _ hι := h.dist_est hG (hι.trans hm)
  lower_est hG _ _ _ _ _ _ hι hκ := h.lower_est hG (hι.trans hm) (hκ.trans hm)
  upper_est hG _ _ _ _ _ _ hι hκ := h.upper_est hG (hι.trans hm) (hκ.trans hm)

private lemma best : ∃ P : Palette S k D, P.Exact ∧
    ∀ n ≤ k, (∃ Q : Palette S k D, Q.Good n) → P.Good n := by
  classical
  let R n := ∃ Q : Palette S k D, Q.Good n
  by_cases h : ∃ n ≤ k, R n
  · obtain ⟨n,hn,h⟩ := h
    obtain ⟨P,hP⟩ := Nat.findGreatest_spec (P := R) hn h
    exact ⟨P,hP.toExact, fun _ hm h => mono hP (Nat.le_findGreatest hm h)⟩
  · exact ⟨dry,exact_dry, fun m hm h' => (h ⟨m,hm,h'⟩).elim⟩

/-- Diagonal choice: suffice to construct palettes separately at each size bound. -/
lemma finite_suffices (h : ∀ n, ∀ᶠ k in atTop, ∀ D, Den k D →
    ∃ P : Palette S k D, P.Good n) : Spec S (palette S) := by
  apply Classical.epsilon_spec
  choose P hP hp using (fun k D => best (S := S) (k := k) (D := D))
  refine ⟨P,hP,fun n => ?_⟩
  filter_upwards [h n, eventually_ge_atTop n] with k hk hn D hd
  exact hp k D n hn (hk D hd)

end OAI.NumberTheory.Langlands.Noise.Palette

namespace OAI.NumberTheory.Langlands.Noise.Cloud

open Langlands

open Langlands.EN Langlands.Lab Probability.Langlands.Cov

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {S : Setup E K} {k D : ℕ} {C : Cloud S k D}
  {ι κ : Type} [Fintype ι] [Fintype κ]
  {G : Geo finiteKit}

local notation "A" => Word K k


lemma haze_pos : 0 < haze k := Real.exp_pos _

lemma budget_nonneg : 0 ≤ budget k := Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- Allowed list length. -/
def count (k : ℕ) := ⌊Real.exp (2 * budget k)⌋₊

/-- State cost (over unit entropy rate) for TV error `haze`. -/
def toll (n : ℕ) (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] (k : ℕ) : ℝ :=
  2 * √(4 * √(haze k) + haze k * (n * mass K k))

variable (K) in
@[mk_iff]
structure Budget (n k : ℕ) : Prop where
  edge : left k < right K k
  count_ge : Real.exp (budget k) + 1 ≤ count k
  spread : √(Real.exp (budget k) / count k) ≤ haze k
  error : toll n K k + 2 * √(2 * budget k) ≤ √(mass K k) * (loss k / 2)
  move : (right K k - left k) * toll n K k ≤ √(mass K k) * tiny k / 8

open _root_.Filter

variable (K) in
lemma eventually_budget (n : ℕ) : ∀ᶠ k in atTop, Budget K n k := by
  have := massUnit_pos K
  simp only [budget_iff, eventually_and, count, toll, right, left, haze, budget,
    mass_linear, loss, tiny]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> eventual_growth

lemma eventually_room : ∀ᶠ k in atTop, Room k := by
  have h : ∀ᶠ k : ℕ in atTop, 14 * ((k : ℝ) ^ (0.87 : ℝ)) ≤ stretch k := by
    unfold stretch
    eventual_growth
  have g : ∀ᶠ k in atTop, 4 ≤ bound k := by unfold bound; eventual_growth
  filter_upwards [h,g] with k h g
  exact ⟨h,g⟩

variable {n : ℕ} {w : ℝ}

lemma speed_rate (hw : HasRate G w) :
    speed G K k = √w * √(mass K k) := by
  rw [speed, hw, Real.sqrt_mul hw.nonneg]
  rfl

lemma Budget.cost (b : Budget K n k) (hw : HasRate G w) :
    √w * toll n K k + 2 * √(w * (2 * budget k)) ≤ speed G K k * (loss k / 2) := by
  rw [Real.sqrt_mul hw.nonneg, mul_left_comm (2 : ℝ), ← mul_add, speed_rate hw, mul_assoc]
  exact mul_le_mul_of_nonneg_left b.error (Real.sqrt_nonneg _)

variable [Channels]

lemma tv_cost (hG : Physical G) (hw : HasRate G w) (hι : Fintype.card ι ≤ n)
    (F H : Channel (ι → A) (ι → A)) (ht : F.tv H ≤ haze k) :
    dist (F.state G) (H.state G) ≤ √w * toll n K k := by
  apply ((Channel.laws hG).tv hw F H).trans
  rw [toll, Real.sqrt_mul hw.nonneg, mul_left_comm (2 : ℝ), log_card]
  have := mass_nonneg K k
  have := haze_pos (k := k)
  gcongr

lemma Conditions.move_est [DecidableEq ι] (b : Budget K n k)
    (hc : C.Conditions n) (hG : Physical G) (hι : Fintype.card ι ≤ n)
    {l : ι → ℕ} (hl : ∀ i, Level k (l i)) {Q} (hQ : SmallPt (reach k) Q)
    {F e} (hm : C.Move l F e) (hm' : C.Move l F⁻¹ e.symm) :
    dist (push e (C.palette.profile G l Q)) (C.palette.profile G l (F • Q)) ≤
      speed G K k * tiny k / 8 := by
  have := hG.cone
  obtain ⟨w, hw⟩ := hG.hasRate
  have f := hc.toIdentities.continuous_leaf hG l Q
  change dist (push e (window (left k) (right K k) (C.leaf G l Q)))
    (window _ _ (C.leaf G l (F • Q))) ≤ _
  rw [Window.push_eq b.edge f e]
  refine (Window.dist_le b.edge (f.pushState e)
    (hc.toIdentities.continuous_leaf hG l (F • Q)) (r := √w * toll n K k)
    (fun t ht => ?_)).trans ?_
  · have he : push e (C.leaf G l Q t) =
        ((C.channel l Q t).relabel e.toEquiv e.toEquiv).state G :=
      ((Channel.laws hG).relabel ..).symm
    rw [he]
    exact tv_cost hG hw hι _ _ (hc.tv hι hl hQ ht hm hm')
  · rw [mul_left_comm _ (√w), speed_rate hw, mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left b.move (Real.sqrt_nonneg _)

lemma Identities.shift_est (b : Budget K n k)
    (hc : C.Identities) (hG : Physical G) {l : ι → ℕ} {Q : Point ι}
    (hl : ∀ t, |t - left k| ≤ stretch k →
      dist (C.leaf G l Q t) (anchor G _ 1) ≤ speed G K k * (loss k / 2))
    (hr : ∀ t, |t - right K k| ≤ stretch k →
      dist (C.leaf G l Q t) 0 ≤ speed G K k * (loss k / 2))
    {s} (hs : |s| ≤ stretch k) {R : Point ι} (h : R.val = Real.exp (2*s) • Q.val) :
    dist (warm (C.palette.profile G l Q) (-s)) (C.palette.profile G l R) ≤
      speed G K k * (loss k * |s|) := by
  have := hG.cone
  have he : C.palette.profile G l R =
      window (left k) (right K k) (fun t => C.leaf G l Q (t+s)) :=
    congrArg (window _ _) (funext (fun t =>
      congrArg (fun p => (Channel.additive p).state G) (hc.shift l Q R t s h)))
  have step {a t} (ht : t ∈ Set.uIcc a (a+s)) : |t-a| ≤ stretch k := by
    apply le_trans _ hs
    rw [abs_le, neg_le_sub_iff_le_add, sub_le_iff_le_add]
    have hp := abs_nonneg s
    have ⟨lo,hi⟩ := abs_le.mp (le_refl |s|)
    exact ⟨by rcases min_le_iff.mp ht.1 with h|h <;> linarith,
      ht.2.trans (max_le (by linarith) (by linarith))⟩
  rw [he]
  exact (Window.shift b.edge (hc.continuous_leaf hG l Q)
    (fun t ht => hl t (step ht)) (fun t ht => hr t (step ht))).trans_eq (by ring)

end OAI.NumberTheory.Langlands.Noise.Cloud

namespace OAI.NumberTheory.Langlands.Noise.Cloud

open FinLaw EN Lab

private lemma mix_list [Channels] {G : Geo finiteKit} (hG : Physical G)
    {w : ℝ} (hw : HasRate G w)
    {A : Type} [AddCommGroup A] [Finite A] (p : FinLaw A)
    (k : ℕ) [NeZero (count k)] (f : Fin (count k) → A) :
    dist ((Channel.additive p).state G) ((Channel.additive (Spread.mix p f)).state G) ≤
      2 * √(w * (2 * budget k)) := by
  classical
  let r := (unif (Fin (count k))).prod p
  refine Channel.dist_additive_list hG hw r Prod.snd (fun z => z.2 + f z.1) (map_snd_prod ..)
    ?_ (s := Finset.univ.image f) ?_ ?_
  · ext y
    simp [Spread.mix, r, prod_eq_bind, map_bind, map_map]
  · rintro ⟨i,x⟩ _
    simp
  · refine le_trans (Nat.cast_le.mpr ?_) (show (count k : ℝ) ≤ _ from Nat.floor_le (by positivity))
    exact Finset.card_image_le.trans (by simp)

private lemma clip_tv {A : Type} [Zero A] [DecidableEq A] (p : FinLaw A) (s : Finset A) :
    p.tv (p.map (fun x => if x ∈ s then x else 0)) ≤ p.prob {x | x ∉ s} := by
  classical
  conv_lhs => lhs; rw [← p.map_id']
  refine (tv_map_map_le ..).trans ?_
  rw [prob_eq_expect, prob_eq_expect]
  refine expect_mono _ fun x _ => ?_
  by_cases h : x ∈ s
  · simp [h]
  · simp only [Set.mem_ofPred, h, not_false_eq_true, ↓reduceIte]
    split <;> simp

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {S : Setup E K} {k D : ℕ} {C : Cloud S k D}
  {ι : Type} [Fintype ι] {G : Geo finiteKit} [Channels] {n : ℕ}

private lemma hot (b : Budget K n k) (hG : Physical G) (hι : Fintype.card ι ≤ n)
    {p : FinLaw (ι → Word K k)} (hp : Concentrated k p) :
    dist ((Channel.additive p).state G) (anchor G _ 1) ≤ speed G K k * (loss k / 2) := by
  classical
  obtain ⟨w,hw⟩ := hG.hasRate
  obtain ⟨s,hs,hc⟩ := hp
  let f x := if x ∈ s then x else 0
  let q := p.map f
  have tv : p.tv q ≤ haze k := (clip_tv ..).trans hs
  refine (dist_triangle _ ((Channel.additive q).state G) _).trans (le_trans ?_ (b.cost hw))
  refine add_le_add (tv_cost hG hw hι _ _ ((Channel.tv_additive ..).trans tv)) ?_
  rw [dist_comm, ← Channel.state_noiseless hG, ← Channel.additive_single_zero]
  refine Channel.dist_additive_list hG hw p (fun _ => 0) f (p.map_const _) rfl
    (s := insert 0 s) ?_ ?_
  · intro x _
    rw [sub_zero]
    by_cases h : x ∈ s <;> simp [f, h]
  · calc
      _ ≤ (s.card : ℝ) + 1 := by exact_mod_cast Finset.card_insert_le ..
      _ ≤ Real.exp (budget k) + 1 := add_le_add hc le_rfl
      _ ≤ count k := b.count_ge
      _ ≤ _ := Nat.floor_le (by positivity)

private lemma cold (b : Budget K n k) (hG : Physical G) (hι : Fintype.card ι ≤ n)
    {p : FinLaw (ι → Word K k)} (hp : Diffuse k p) :
    dist ((Channel.additive p).state G) 0 ≤ speed G K k * (loss k / 2) := by
  obtain ⟨w,hw⟩ := hG.hasRate
  have : NeZero (count k) := by
    have h := lt_of_lt_of_le (by positivity) b.count_ge
    exact ⟨(Nat.cast_pos.mp h).ne'⟩
  obtain ⟨f,hf⟩ := Spread.exists_mix p hp (count k)
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at hf
  refine (dist_triangle _ ((Channel.additive (Spread.mix p f)).state G) _).trans
    (le_trans ?_ (b.cost hw))
  rw [add_comm]
  refine add_le_add ?_ (mix_list hG hw p k f)
  simpa only [Channel.additive_unif, Channel.state_blank hG] using
    tv_cost hG hw hι _ _ ((Channel.tv_additive ..).trans (hf.trans b.spread))

private lemma forecast (b : Budget K n k) (hc : C.Conditions n) : C.Forecast n where
  move hG := hc.move_est b hG
  shift hG _ _ _ hι _ hl _ hQ _ hs _ e :=
    hc.toIdentities.shift_est b hG
      (fun _ ht => hot b hG hι (hc.concentrated hι hl hQ ht))
      (fun _ ht => cold b hG hι (hc.diffuse hι hl hQ ht))
      hs e

end OAI.NumberTheory.Langlands.Noise.Cloud

namespace OAI.NumberTheory.Langlands.Noise

open Cloud

/-- Thermal profiles exist, given clouds. -/
public theorem thermal_of_clouds [Channels] (h : Clouds) : Thermal where
  spec {E K} _ _ _ _ _ S := by
    apply Palette.finite_suffices
    intro n
    filter_upwards [eventually_room, eventually_budget K (2*n+1), h S (2*n+1)]
      with k r b H D hd
    obtain ⟨C,hc⟩ := H D hd
    exact ⟨C.palette, (forecast b hc).good r (hc.toIdentities.palette_exact b.edge) hc.clean⟩

end OAI.NumberTheory.Langlands.Noise
