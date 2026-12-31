module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Clash

/-!
# Coinciding occupancy

Applications of row surplus and collision bounds to pairs of profiles:
* on disjoint supports: finite split cost
* on phase-apart supports: zero split cost
* between a full profile and verticals: two-sided prefix match
* matched clusters: two-sided prefix match; controlled split cost
for complementary prefixes in the exact case.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Site

open Mesh Real

variable {q : Nat.Primes} [Fact q.val.Prime] {K : GField} (w : Site K q)
    {x y : StepProfile K.G} {b d l s c : ℝ} {a a' : Tag K.G}

lemma load_planar (x) (s r) : w.load x 0 s r = w.P.fold x s r := by simp [load]
lemma load_vertical (d s r) : w.load 0 d s r = d / w.fee := by simp [load]

lemma load_planar_scale (x) {t} (ht : 0 ≤ t) (s r) :
    w.load (x.scale t) 0 s r = t * w.load x 0 s r := by
  rw [load_planar,load_planar,w.P.fold_scale,max_eq_left ht]

lemma vertical {r z} (h : w.Uses 0 d s r z) : z = none := by
  cases z
  · rfl
  · exact (h.2 rfl).elim

lemma planar {r z} (h : w.Uses x 0 s r z) : ∃ a, z = some a := by
  cases z
  · exact (lt_irrefl (0:ℝ) h).elim
  · exact ⟨_,rfl⟩

lemma unsqueeze {r z t} (h : w.Uses (x.scale t) 0 s r z) : w.Uses x 0 s r z := by
  obtain ⟨a,rfl⟩ := w.planar h
  refine ⟨h.1,fun e => h.2 ?_⟩
  unfold weight at *
  rw [StepProfile.scale_apply,e,mul_zero]

lemma bound_load (y d) : ∃ b : ℝ, 0 ≤ b ∧ ∀ s r, w.load y d s r ≤ b :=
  let ⟨a,h⟩ := (Set.finite_range (w.loadBound y d)).bddAbove
  ⟨max a 0,le_max_right ..,fun s r => (w.le_loadBound y d s r).trans
    ((h ⟨r,rfl⟩).trans (le_max_left ..))⟩

lemma fold_ne (hs : s ∈ shell q) {r z} (h : w.Uses x 0 s r z) :
    w.P.fold x s r ≠ 0 := by
  classical
  obtain ⟨a,rfl⟩ := w.planar h
  rw [fold_eq _ w.log x hs]
  apply ne_of_gt
  apply (summable_weight_mul x hs _).tsum_pos _ a
  · simpa only [show row w.P a = r from h.1, ite_true,mul_one] using
      (weight_nonneg ..).lt_of_ne' h.2
  · intro
    apply mul_nonneg (weight_nonneg ..); split <;> norm_num

lemma apart (h : w.P.Apart x y) : ∃ b, w.SplitCost x y 0 0 b := by
  obtain ⟨b,hb,bd⟩ := w.bound_load y 0
  refine ⟨b,le_rfl,hb,fun s _ => bd s,?_⟩
  intro s hs a ha z hz
  exact ((h _ _).elim (w.fold_ne hs (z := some a) ⟨rfl,ha⟩) (w.fold_ne hs hz)).elim

lemma disjoint (h : Disjoint x y) (d) : ∃ c b, w.SplitCost x y d c b := by
  obtain ⟨C,hC⟩ := (Set.finite_range (Function.uncurry w.P.contact)).bddAbove
  let c := max w.fee C
  have hf : w.fee ≤ c := le_max_left ..
  obtain ⟨b,hb,bd⟩ := w.bound_load y d
  refine ⟨c,b,w.fee_pos.le.trans hf,hb,fun s _ => bd s,?_⟩
  intro s _ a ha z hz
  rw [mul_comm c]
  have hp := (zpow_pos (pos q) a.1).le
  cases z with
  | none => exact ⟨by simp, mul_le_mul_of_nonneg_left hf hp⟩
  | some b =>
    constructor
    · rintro ⟨⟩
      exact ((StepProfile.disjoint_iff.mp h) _ _).elim ha hz.2
    rw [touch]
    split
    · exact mul_le_mul_of_nonneg_left
        ((hC ⟨(a.2,b.2),rfl⟩).trans (le_max_right ..)) hp
    · exact mul_le_mul (zpow_le_zpow_right₀ (one_lt q).le (min_le_left ..))
        hf w.fee_pos.le hp

/-- Strict peak room lets a digit contain a master through positive depth. -/
lemma pocket (h : ∀ r, w.P.peak x r * w.P.L < d * w.P.e) :
    ∃ δ c, 0 < δ*c ∧ w.Outrun x 0 0 d δ c := by
  have : Nonempty w.Row := ⟨w.P.row 1⟩
  obtain ⟨r,hr⟩ := Finite.exists_max (w.P.peak x)
  have hp : w.P.peak x r < d / w.fee := by
    rw [fee,div_div_eq_mul_div,lt_div_iff₀ (L_pos q),← w.log]
    exact h r
  refine ⟨_,_,mul_pos (sub_pos.mpr hp) (w.pay_pos x), ?_, ?_, (w.pay_pos x).le⟩
  · intro s _ k z z' hz hz' _
    obtain ⟨a,rfl⟩ := w.planar hz
    rw [w.vertical hz']
    exact w.pay_le hz
  · intro s _ k _
    rw [load_planar,load_vertical]
    linarith [(w.P.le_peak w.valid.L_pos x s k).trans (hr k)]

lemma above_vertical (hl : x.Above l) {r z} (hz : w.Uses x 0 s r z) :
    w.fee * exp l ≤ w.touch z none * exp s := by
  obtain ⟨a,rfl⟩ := w.planar hz
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hl hz.2)) w.fee_pos.le).trans ?_
  rw [touch,exp_rise]
  exact le_of_eq (by ring)

lemma full (hb : w.P.Full b x) (hl : x.Above l) {t u} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    w.Outrun (x.scale t) 0 0 (u*(b*w.fee)) ((u-t)*b) (w.fee*exp l) ∧
    w.Outrun 0 (t*(b*w.fee)) (x.scale u) 0 ((u-t)*b) (w.fee*exp l) := by
  have pos := mul_nonneg w.fee_pos.le (exp_pos l).le
  refine ⟨⟨?_,?_,pos⟩,?_,?_,pos⟩
  · intro s _ r z z' hz hz' _
    rw [w.vertical hz']
    exact w.above_vertical hl (w.unsqueeze hz)
  · intro s _ r _
    rw [w.load_planar_scale x ht,load_planar,hb,load_vertical,
      ← mul_assoc u, mul_div_cancel_right₀ _ w.fee_pos.ne']
    linarith
  · intro s _ r z z' hz hz' _
    rw [w.vertical hz,touch_comm]
    exact w.above_vertical hl (w.unsqueeze hz')
  · intro s _ r _
    rw [w.load_planar_scale x hu,load_planar,hb,load_vertical,
      ← mul_assoc t, mul_div_cancel_right₀ _ w.fee_pos.ne']
    linarith


lemma veil_fold (h : w.P.Veil l b x) (hs : s ∈ Set.Ico l (l+w.P.L)) (r) :
    w.P.fold x s r = w.P.raw x s r :=
  StepProfile.fold_of_short _ w.valid.L_pos _ (x.lump_support _ h.interval) hs r

lemma veil_choice (h : w.P.Veil l b x) (s r) :
    w.P.fold x s r = 0 ∨ w.P.fold x s r = b := by
  obtain ⟨i,hi⟩ := (existsUnique_add_zsmul_mem_Ico w.valid.L_pos s l).exists
  rw [zsmul_eq_mul] at hi
  rw [← w.P.fold_period x s r i,w.veil_fold h hi]
  exact h.flat ..

lemma veil_le (h : w.P.Veil l b x) (s r) : w.P.fold x s r ≤ b := by
  rcases w.veil_choice h s r with e | e <;> rw [e]
  exact h.nonneg

variable {j : ℕ} (h : w.P.Cluster l j b c x y)
include h

lemma equal_fold (s r) : w.P.fold x s r = w.P.fold y s r := by
  obtain ⟨i,hi⟩ := (existsUnique_add_zsmul_mem_Ico w.valid.L_pos s l).exists
  rw [zsmul_eq_mul] at hi
  rw [← w.P.fold_period x s r i, ← w.P.fold_period y s r i,
    w.veil_fold h.left hi,h.equal,
    ← w.P.fold_period y _ _ j,Int.cast_natCast,zpow_natCast,w.veil_fold h.right]
  rw [Set.mem_Ico] at *
  constructor <;> linarith

lemma align {F : K.G → K.G → Prop} (p : w.P.AtMatch j x y F)
    (ha : weight q x s a ≠ 0) (hb : weight q y s a' ≠ 0)
    (he : w.seat a = w.seat a') :
    a'.1 = a.1 + j ∧
    F a.2 a'.2 ∧
    l ≤ rise q s a.1 ∧
    w.touch (some a) (some a') = q.val ^ a.1 * w.P.cross j a.2 a'.2 := by
  have i : rise q s a.1 ∈ Set.Ico l (l+w.P.L) :=
    (show (rise q s a.1,a.2) ∈ Band.Ico _ _ from h.left.interval ha)
  have i' : rise q s a'.1 ∈ Set.Ico (l+j*w.P.L) (l+j*w.P.L+w.P.L) :=
    (show (rise q s a'.1,a'.2) ∈ Band.Ico _ _ from h.right.interval hb)
  have add : rise q s (a.1 + j) = rise q s a.1 + j*w.P.L := by
    rw [w.log,rise_add,rise,Int.cast_natCast]
  have e : a'.1 = a.1 + j := by
    rw [w.log] at i' i add
    apply rise_unique i'
    rw [add]
    exact ⟨by linarith [i.1], by linarith [i.2]⟩
  rw [weight] at ha hb
  rw [e,add] at hb
  have he' : w.P.row a'.2 = (w.P.step ^ j) (w.P.row a.2) := by
    rw [← zpow_natCast]
    apply (w.P.step ^ (-a'.1)).injective
    rw [← Equiv.Perm.mul_apply, ← zpow_add, show -a'.1 + j = -a.1 by omega]
    exact he.symm
  refine ⟨e,p ha hb he',i.1,?_⟩
  rw [touch,PhaseData.cross,min_eq_left (by omega),fee,w.log]
  split_ifs <;> first | rfl | omega

lemma cross_lower {r z z'} (ha : w.Uses x 0 s r z) (hb : w.Uses y 0 s r z')
    (ne : z ≠ z') :
    c * exp l ≤ w.touch z z' * exp s := by
  obtain ⟨a,rfl⟩ := w.planar ha
  obtain ⟨a',rfl⟩ := w.planar hb
  obtain ⟨e,p,i,k⟩ := w.align h h.contact ha.2 hb.2 (ha.1.trans hb.1.symm)
  rcases p with ⟨hj,he⟩ | le
  · exact (ne (congrArg some (Prod.ext (by omega) he))).elim
  · refine (mul_le_mul le (exp_le_exp.mpr i) (exp_pos _).le (h.nonneg.trans le)).trans ?_
    rw [exp_rise,k]
    exact le_of_eq (by ring)

omit h in
private lemma plus_aux {xl yb t u b : ℝ} (e : xl = yb) (p : xl = 0 ∨ xl = b)
    (hp : 0 < t * xl) :
    t * xl + (u-t)*b ≤ u * yb := by
  rcases p with rfl | rfl
  · simp at hp
  · rw [← e]; exact le_of_eq (by ring)

lemma cluster {t u} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    w.Outrun (x.scale t) 0 (y.scale u) 0 ((u-t)*b) (c*exp l) ∧
    w.Outrun (y.scale t) 0 (x.scale u) 0 ((u-t)*b) (c*exp l) := by
  have pos := mul_nonneg h.nonneg (exp_pos l).le
  refine ⟨⟨?_,?_,pos⟩,?_,?_,pos⟩
  · intro _ _ _ _ _ hx hy
    exact w.cross_lower h (w.unsqueeze hx) (w.unsqueeze hy)
  · intro s _ r
    rw [w.load_planar_scale _ ht,w.load_planar_scale _ hu,load_planar,load_planar]
    exact plus_aux (w.equal_fold h s r) (w.veil_choice h.left s r)
  · intro _ _ _ _ _ hy hx ne
    rw [touch_comm]
    exact w.cross_lower h (w.unsqueeze hx) (w.unsqueeze hy) (Ne.symm ne)
  · intro s _ r
    rw [w.load_planar_scale _ ht,w.load_planar_scale _ hu,load_planar,load_planar]
    exact plus_aux (w.equal_fold h s r).symm (w.veil_choice h.right s r)

lemma cluster_exact (he : w.P.Exact j c x y) (t : ℝ) {u} (hu : 0 ≤ u) :
    w.SplitCost (x.scale t) (y.scale u) 0 c (u*b) := by
  refine ⟨h.nonneg,mul_nonneg hu h.right.nonneg, ?_, ?_⟩
  · intro s _ r
    rw [w.load_planar_scale _ hu,load_planar]
    exact mul_le_mul_of_nonneg_left (w.veil_le h.right s r) hu
  · intro s _ a ha z hz
    obtain ⟨a',rfl⟩ := w.planar hz
    have hx := w.unsqueeze (z := some a) ⟨rfl,ha⟩
    have hy := w.unsqueeze hz
    obtain ⟨e,⟨p,k⟩,-,eq⟩ := w.align h he hx.2 hy.2 hy.1.symm
    rw [eq,k,mul_comm]
    refine ⟨?_,le_rfl⟩
    rintro ⟨⟩
    exact p (by omega) rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Site
