module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Sweep

/-!
# Sheet reset and interpolation from sweeping

* Match rectangles for a phase-full profile against any digit width.
  Derived from prefix matches at equal widths by allowing scaling up.
* Projecting out away-digits to any target width, phase-uniform
  profiles realize their full length up to target width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

open Filter Thick Real

namespace Sweep

variable {K P : GField} {r : Request K P} {v : r.V}
variable {I : Type} {F : Filter I} {d : I → Disk r v} (s : Sweep F d)
variable {x y : StepProfile K.G}

local notation "Ph" => r.phase v.val

private lemma ratio {u m : ℝ} (h : 0 ≤ u) (hle : u ≤ m) :
    0 ≤ u / m ∧ u / m ≤ 1 ∧ (u/m)*m = u := by
  rcases (h.trans hle).eq_or_lt with e|e
  · subst m; rw [hle.antisymm h]; simp
  exact ⟨div_nonneg h e.le, (div_le_one e).mpr hle, div_mul_cancel₀ _ e.ne'⟩

variable {c u m a b w : ℝ}

local notation "ρ" => (PhaseData.L Ph / PhaseData.e Ph)

private lemma rate_pos : 0 < ρ :=
  div_pos (r.place v).phaseData_valid.L_pos (Nat.cast_pos.mpr (r.place v).phaseData_valid.e_pos)

abbrev digitRect (d : Disk r v) (u : ℝ) :=
  d.R.sp v.val (d.digit v.val.p u)

include s

private lemma contact (hw : 0 ≤ w) (hf : (Ph).Full w x) (hc : x.Above c) :
    ∀ᶠ i in F, Fold.Match (fun t => (d i).rect (x.scale t))
      (fun t => digitRect (d i) (t * (w * ρ))) (w * ρ * exp c) := by
  filter_upwards [s.hub, s.admit x, s.fit x] with i h hx hh
  exact h.own hx hw hf hc hh

lemma covers (hw : 0 ≤ w) (hf : (Ph).Full w x) (hc : x.Above c)
    (hm : m = w * ρ) (hu : 0 ≤ u) (hab : a ≤ b)
    (depth : b - a ≤ (m - u) * exp c) :
    ∀ᶠ i in F, digitRect (d i) u a b ≤ (d i).rect x a b := by
  have h := (sub_nonneg.mpr hab).trans depth
  obtain ⟨h0,h1,e⟩ := ratio hu (sub_nonneg.mp (nonneg_of_mul_nonneg_left h (exp_pos c)))
  filter_upwards [s.contact hw hf hc] with i hi
  rw [← hm] at hi
  have dep : b - a ≤ (1 - u/m) * (m * exp c) := by
    rw [← mul_assoc, sub_mul, e, one_mul]
    exact depth
  have h' := (hi _ _ h0 h1 le_rfl _ _ dep).2
  beta_reduce at h'
  rwa [StepProfile.scale_one, e] at h'

lemma covered (hw : 0 ≤ w) (hf : (Ph).Full w x) (hc : x.Above c)
    (hm : m = w * ρ) (hab : a ≤ b)
    (depth : b - a ≤ (u - m) * exp c) :
    ∀ᶠ i in F, (d i).rect x a b ≤ digitRect (d i) u a b := by
  rcases hw.eq_or_lt with rfl|hw'
  · have hx : x = 0 := by
      ext t g
      exact (((Ph).le_fold (r.place v).phaseData_valid.L_pos x t g).trans
        (hf _ _).le).antisymm (x.nonneg t g)
    filter_upwards [s.zero a b] with i e
    rw [hx, e]
    exact bot_le
  have m0 : 0 < m := hm.symm ▸ mul_pos hw' rate_pos
  have le : m ≤ u := sub_nonneg.mp
    (nonneg_of_mul_nonneg_left ((sub_nonneg.mpr hab).trans depth) (exp_pos c))
  let z := u/m
  have hz : 0 ≤ z := div_nonneg (m0.le.trans le) m0.le
  have full : (Ph).Full (z*w) (x.scale z) := by
    intro t g
    rw [PhaseData.fold_scale, max_eq_left hz, hf]
  have above : (x.scale z).Above c :=
    fun _ _ hn => hc (fun e => hn (by rw [StepProfile.scale_apply, e, mul_zero]))
  have wid : z * w * ρ = u := by
    rw [mul_assoc, ← hm]
    exact div_mul_cancel₀ _ m0.ne'
  obtain ⟨h0,h1,e⟩ := ratio m0.le le
  have eq : (x.scale z).scale (m/u) = x := by
    ext
    rw [StepProfile.scale_apply, StepProfile.scale_apply, max_eq_left h0, max_eq_left hz,
      ← mul_assoc, show z = u / m from rfl, ← mul_div_assoc, e, div_self m0.ne', one_mul]
  filter_upwards [s.contact (mul_nonneg hz hw) full above] with i hi
  rw [wid] at hi
  have dep : b - a ≤ (1 - m/u) * (u * exp c) := by
    rw [← mul_assoc, sub_mul, e, one_mul]
    exact depth
  have h' := (hi _ _ h0 h1 le_rfl _ _ dep).1
  beta_reduce at h'
  rwa [eq, one_mul] at h'

/-- Projection cutting away digits to width H. -/
structure Away (d : Disk r v) (a b H : ℝ) {Y : d.R.L v.val}
    (f : Mor (d.R.win v.val d.X a b) Y) (δ : Digits) : Prop where
  nonneg : 0 ≤ δ
  width : H + δ.total = d.W
  away : δ v.val.p = 0
  ker : f.ker = d.R.sp v.val (d.digits δ) a b
  len : len _ Y = max (b-a) 0 * (K.d * H)

theorem project {H : ℝ} (hH : 0 ≤ H) (hun : (Ph).Uniform x) (a b) (hab : a ≤ b) :
    ∀ᶠ i in F, ∀ {Y} {f : Mor _ Y} {δ}, Away (d i) a b H f δ →
      rk (f.push ((d i).rect x a b)) = K.d * (b-a) * min H ((Ph).cost x) := by
  have hL : 0 < (Ph).L := (r.place v).phaseData_valid.L_pos
  have e : x.mass = K.d * (Ph).cost x := by
    rw [← K.card_G]
    exact ((Ph).mass_eq_iff hL x).mpr hun
  have ha := sub_nonneg.mpr hab
  let u := min H ((Ph).cost x)
  let t := u / (Ph).cost x
  have ht : 0 ≤ t ∧ t ≤ 1 ∧ t * (Ph).cost x = u :=
    ratio (le_min hH ((Ph).cost_nonneg hL x)) (min_le_right ..)
  have mono : x.scale t ≤ x :=
    (StepProfile.scale_mono le_rfl ht.2.1).trans_eq x.scale_one
  filter_upwards [s.hub, s.rk_rect x a b, s.rk_rect (x.scale t) a b, s.admit (x.scale t),
    s.mono mono a b] with i h rx ry adm hxy
  rw [max_eq_left ha, StepProfile.mass_scale, e, max_eq_left ht.1, mul_left_comm t, ht.2.2]
    at ry
  rw [max_eq_left ha, e] at rx
  intro Y f δ hf
  rw [mul_comm (K.d : ℝ) (b-a), mul_assoc]
  apply le_antisymm
  · rcases min_choice H ((Ph).cost x) with z|z
    · rw [z, ← max_eq_left ha, ← hf.len, ← Sb.rk_top]
      exact rk_mono le_top
    · rw [z, ← rx]; exact (len _).sb_push_le ..
  · have disj : (d i).rect (x.scale t) a b ⊓ f.ker = ⊥ := by
      rw [hf.ker]
      refine h.away adm hf.nonneg hf.away ?_ a b
      rw [(Ph).cost_scale hL, max_eq_left ht.1, ht.2.2, ← hf.width]
      exact add_le_add (min_le_left ..) le_rfl
    have push := (len _).sb_push_add f ((d i).rect (x.scale t) a b)
    rw [disj, Length.sb_bot, add_zero] at push
    exact (push.trans ry).ge.trans (rk_mono (f.push_mono hxy))

omit s

lemma mass_profile (J : Band K.G) (w : ℝ) :
    (J.profile w).mass = K.d * mass (max w 0) J := by
  have hn : (Nat.card K.G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [← K.card_G, Band.mass_profile, mass, mul_left_comm (Nat.card K.G : ℝ),
    mul_div_cancel₀ _ hn]

variable {ι : Type} [Fintype ι] {J : ι → Band K.G} {w : ι → ℝ}

lemma cost_sum (hu : (Ph).Uniform (∑ i, (J i).profile (w i))) (hw : 0 ≤ w) :
    (Ph).cost (∑ i, (J i).profile (w i)) = ∑ i, mass (w i) (J i) := by
  have hL : 0 < (Ph).L := (r.place v).phaseData_valid.L_pos
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr K.d_pos.ne')
  rw [Finset.mul_sum, ← K.card_G, ← ((Ph).mass_eq_iff hL _).mpr hu, StepProfile.mass_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mass_profile, K.card_G, max_eq_left (show 0 ≤ w i from hw i)]

lemma above_sum (h : ∀ i, c ≤ (J i).left) :
    (∑ i, (J i).profile (w i)).Above c := by
  intro t g hne
  rw [StepProfile.sum_apply] at hne
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hj := (J i).support_profile_le (w i) (x := (t,g)) hi
  exact (h i).trans ((J i).le_hull hj).1

end Sweep
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
