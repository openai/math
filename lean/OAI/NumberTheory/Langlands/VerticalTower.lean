module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Gate
import OAI.NumberTheory.Langlands.LFieldFrobenius
import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Kernel
import OAI.NumberTheory.Langlands.FinPlace.InertiaFix
import OAI.NumberTheory.Langlands.FinPlace.AlmostUnram
import OAI.NumberTheory.Langlands.FinPlace.Absolute

/-!
# The vertical arena at finite levels of a Galois tower

Input: tower with log-degree growing at most linearly and bounded ramification
support. Level k sets the coarse field; the tickets for the less precise lifts
use the intermediate level chunk(n). Readiness for the arithmetic incidence
theorem is verified except for the root-discriminant input.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

open Restr Incidence Season _root_.Filter _root_.Finset
open Real (log exp)

variable {F : Type} [Field F] [NumberField F]
    {ι : ClosureHom ℚ F}
    {cmp : ℕ → AbsGal F → AbsGal F → Prop} {T : Set (FinPlace F)}

structure Tower (ι : ClosureHom ℚ F) (cmp : ℕ → AbsGal F → AbsGal F → Prop)
    (T : Set (FinPlace F)) where
  finite : T.Finite
  nonempty : T.Nonempty
  L : ℕ → GField
  mono : Monotone L
  over (n) : Over ι (L n)
  growth : ∃ a : ℝ, 0 ≤ a ∧ ∀ n, log (L n).d ≤ a * (n + 1)
  fine (n) (g g') : label ι (L n) g = label ι (L n) g' → cmp n g g'
  bad : Finset Nat.Primes
  good v : v ∈ T → v.p ∉ bad
  clear (n) (p) : p ∉ bad → Clear (L n) p

namespace Tower

variable (t : Tower ι cmp T)

def tests : Finset Nat.Primes := (t.finite.image FinPlace.p).toFinset

theorem test {v} (hv : v ∈ T) : v.p ∈ t.tests :=
  (Set.Finite.mem_toFinset _).mpr ⟨_, hv, rfl⟩

theorem exists_anchor : ∃ p : Nat.Primes, 29 ≤ p.val ∧ p ∉ t.bad ∧ p ∉ t.tests := by
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes
    (max 29 ((t.bad ∪ t.tests).sup (fun p => p.val) + 1))
  let q : Nat.Primes := ⟨p, hp'⟩
  have hi : q ∉ t.bad ∪ t.tests := by
    intro h
    exact (le_sup (f := fun p => p.val) h).not_gt (le_of_max_le_right hp)
  simp only [mem_union, not_or] at hi
  exact ⟨q, le_of_max_le_left hp, hi⟩

def anchor : Nat.Primes := t.exists_anchor.choose
def blocked : Finset Nat.Primes := insert t.anchor t.bad

def req (n) : Request (t.L n) (t.L n) where
  le := le_rfl
  primes := insert t.anchor (t.tests ∪ need (t.L n) (scale n).R)
  coords := ∅
  anchor := t.anchor

def path (n) : Route (t.req n).V (t.L n).G := route (t.req n) t.blocked (scale n) id

def width (k : ℕ) (v : FinPlace F) : ℝ := wheel (t.L k) v.p

theorem exists_cap (k) : ∃ c : ℝ, 0 < c ∧ 2 * (t.L k).d ≤ c ∧
    ∀ v ∈ T, t.width k v + 1 ≤ c ∧ log v.q ≤ c := by
  obtain ⟨c, hc⟩ := (t.finite.image (fun v => max (t.width k v + 1) (log v.q))).bddAbove
  exact ⟨max c (2 * (t.L k).d),
    lt_max_of_lt_right (mul_pos (by norm_num) (by exact_mod_cast Module.finrank_pos)),
    le_max_right .., fun v hv => max_le_iff.mp ((hc ⟨_, hv, rfl⟩).trans (le_max_left ..))⟩

def cap (k : ℕ) : ℝ := (t.exists_cap k).choose

theorem cap_pos (k) : 0 < t.cap k := (t.exists_cap k).choose_spec.1

theorem cap_d (k) : 2 * (t.L k).d ≤ t.cap k := (t.exists_cap k).choose_spec.2.1

theorem cap_width (k) {v} (hv : v ∈ T) : t.width k v + 1 ≤ t.cap k :=
  ((t.exists_cap k).choose_spec.2.2 _ hv).1

theorem cap_step (k) {v} (hv : v ∈ T) : log v.q ≤ t.cap k :=
  ((t.exists_cap k).choose_spec.2.2 _ hv).2

/-- Internal conditions. -/
structure Late (k n : ℕ) : Prop where
  season : Season n
  range : t.cap k ≤ early n / 2
  lower : k ≤ chunk n
  upper : chunk n ≤ n
  small : ((t.L n).d : ℝ) ≤ exp (scale n).R
  weight : (scale n).d ≤ ((t.L (chunk n)).d : ℝ)⁻¹

theorem beats_linear (a : ℝ) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, a * ((n:ℝ) + 1) + b ≤ (scale n).R := by
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually
    (eventually_ge_atTop (max 1 (2*a+|b|)))] with n hn
  obtain ⟨hn1, hn⟩ := max_le_iff.mp hn
  change _ ≤ (n:ℝ)^2
  nlinarith [le_abs_self b, abs_nonneg b]

theorem eventually_late (k : ℕ) : ∀ᶠ n in atTop, t.Late k n := by
  obtain ⟨a, ha, hg⟩ := t.growth
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_season, early_top.eventually (eventually_ge_atTop (2*t.cap k)),
    ht.eventually (eventually_ge_atTop (k:ℝ)), ht.eventually (eventually_ge_atTop a),
    beats_linear a 0] with n h hr hk hl hu
  rw [add_zero] at hu
  change a ≤ log n at hl
  have hc : (chunk n : ℝ) ≤ log n := Nat.floor_le (ha.trans hl)
  refine ⟨h, by linarith only [hr], Nat.le_floor hk, ?_, ?_, ?_⟩
  · have hc' := hc.trans (Real.log_le_sub_one_of_pos (by linarith only [h.n_big]))
    exact_mod_cast hc'.trans (sub_le_self _ zero_le_one)
  · exact (Real.log_le_iff_le_exp (by exact_mod_cast Module.finrank_pos)).mp
      ((hg n).trans hu)
  · change (E n ^ 4)⁻¹ ≤ _
    apply le_of_eq_of_le (one_div _).symm
    rw [← one_div ((t.L (chunk n)).d : ℝ)]
    apply one_div_le_one_div_of_le (by exact_mod_cast Module.finrank_pos)
    rw [E, ← Real.exp_nat_mul]
    apply (Real.log_le_iff_le_exp (by exact_mod_cast Module.finrank_pos)).mp
    refine (hg _).trans ?_
    norm_num
    nlinarith [h.log_big]

theorem anchor_spec :
    29 ≤ t.anchor.val ∧ t.anchor ∉ t.bad ∧ t.anchor ∉ t.tests :=
  t.exists_anchor.choose_spec

theorem clear_of (n) (p) (hp : p ∉ t.blocked) : Clear (t.L n) p :=
  t.clear n p fun h => hp (mem_insert_of_mem h)

theorem eventually_ready (c b : ℝ) :
    ∀ᶠ n in atTop, Ready c b (t.req n) t.blocked (scale n) := by
  have high (x : ℝ) : ∀ᶠ n in atTop, x ≤ (scale n).R := by
    simpa using beats_linear 0 x
  filter_upwards [eventually_season, high c, high b, high (log t.anchor.val),
    high t.blocked.card] with n h hc hb ha hd
  refine ⟨⟨t.anchor_spec.1, t.clear _ _ t.anchor_spec.2.1⟩, h.valid, hc, hb, ha, ?_,
    t.clear_of n, mem_insert_self .., hd⟩
  intro p hp
  exact mem_insert_of_mem (mem_union_right _ hp)

theorem clean (n) {v} (hv : v ∈ T) : Clear (t.L n) v.p := t.clear n _ (t.good _ hv)

theorem multiple (k) {v} (hv : v ∈ T) :
    ∃ j : ℕ, t.width k v = j * log v.q :=
  wheel_multiple (t.over k) v (t.clean k hv)

namespace Late

variable {t} {k n : ℕ} (h : t.Late k n)

include h

theorem gate : Gate (t.req n) t.blocked (scale n) :=
  ⟨t.clear_of n, h.small, mem_insert_self .., mem_insert_self ..⟩

theorem span {v} (hv : v ∈ T) : Span n (t.width k v) :=
  ⟨wheel_lower .., (le_add_of_nonneg_right zero_le_one).trans ((t.cap_width k hv).trans h.range)⟩

theorem test {v} (hv : v ∈ T) : Gate.Test (t.req n) t.blocked (scale n) (t.L k) v := by
  refine ⟨t.clean k hv, ?_, mem_insert_of_mem (mem_union_left _ (t.test hv)), ?_⟩
  · intro hp
    rcases mem_insert.mp hp with he | he
    · exact t.anchor_spec.2.2 (he ▸ t.test hv)
    exact t.good v hv he
  · refine (log_le_q v).trans ((t.cap_step k hv).trans (h.range.trans ?_))
    linarith only [h.season.early_le, h.season.n_le', h.season.n_big]

theorem le : t.L k ≤ t.L n := t.mono (h.lower.trans h.upper)

def deck (h : t.Late k n) : Deck (AbsGal F) (t.L n).G (t.L k).G :=
  galDeck (t.over k) h.le

theorem billable : Billable (galBoard cmp T) n (t.path n) h.deck :=
  h.gate.billable (t.over k) h.le (t.fine n)

theorem size : ((t.L k).d : ℝ) ≤ n := by
  linarith only [t.cap_d k, h.range, h.season.early_le, h.season.n_big]

theorem reg (g) : RegularSet (t.L n) (scale n).R (h.deck.fiber g) := by
  refine ⟨t.L k, h.le, h.size.trans h.season.n_le', fun l l' he => ?_⟩
  rw [Deck.mem_fiber, Deck.mem_fiber]
  rw [show h.deck.base l = h.deck.base l' from he]

theorem arena (hp : (t.path n).Good) :
    Arena (galBoard cmp T) k (t.cap k) n (t.path n) h.deck (t.width k)
      (RegularSet (t.L n) (scale n).R) where
  season := h.season
  eq_scale := rfl
  small := by rw [GField.card_G]; exact h.size
  regular := h.reg
  tests := t.nonempty
  coarse i := t.fine k _ _ ((label_tag_one (t.over k) h.le i).trans (map_one _).symm)
  fine := t.fine n
  charge {v y} hv _ g g' := by
    apply h.billable.charged hp (h.span hv).pos (t.cap_width k hv)
    have hk : (Nat.card h.deck.Keys : ℝ) ≤ (t.L k).d := by
      rw [← GField.card_G]
      exact_mod_cast Nat.card_le_card_of_injective _ Subtype.val_injective
    refine hk.trans ?_
    have hl := mul_le_mul_of_nonneg_right (h.span hv).1 (t.cap_pos k).le
    linarith only [hl, t.cap_d k]
  span := h.span
  step {v} hv :=
    ⟨(log_pos _).le.trans (log_le_q _), (t.cap_step k hv).trans h.range⟩
  single hv := h.gate.single (t.over k) h.le (h.test hv)
  multi {v} hv ψ hc := by
    obtain ⟨r, hσ, he, hw⟩ :=
      h.gate.multi (t.over k) h.le (h.test hv) (t.mono h.lower) (t.mono h.upper)
        (t.clean _ hv) h.weight ψ hc
    refine ⟨r, hσ, fun i => ?_, fun i => t.fine _ _ _ (he i), hw⟩
    have hi := congrArg (GField.res (t.mono h.lower)) (he i)
    rw [res_label, res_label] at hi
    rw [← key_eq (t.over k) h.le] at hi
    exact hi

end Late
end Tower
end OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

end
end

/-!
## Tower construction from rows

Cut out the normal envelope of joint kernel congruences.
-/

namespace OAI.NumberTheory.Langlands

open FinPlace _root_.Filter
open Real (log)

variable {F : Type} [Field F] [NumberField F]
    (ι : ClosureHom ℚ F)

private theorem inertiaTest (v : FinPlace ℚ) :
    v.Unram F ↔ ∀ σ ∈ AbsGal.inertia v.Comp, v.loc.galMap σ ∈ ι.range.normalCore := by
  rw [← unramOf_iff_loc, show ι.base = algebraMap ℚ F from Subsingleton.elim ..,
    unramOf_algebraMap]

public theorem ClosureHom.unram_normal_iff (v : FinPlace ℚ) :
    v.Unram (LField.of ι).normal ↔ v.Unram F := by
  have he : (LField.of ι).normal.base.range = ι.range.normalCore := by
    change (LField.of ι).normal.U.toSubgroup = _
    rw [LField.U_normal, LField.U_of]
    rfl
  rw [inertiaTest (LField.of ι).normal.base, inertiaTest ι, he, Subgroup.normalCore_eq_self]

namespace WeightMonodromy.Vertical

private theorem envelope_growth (U : ℕ → OpenSubgroup (AbsGal F))
    (hu : ∀ n, (U n).toSubgroup.Normal)
    (B : ℕ) (hb : ∀ n, (U n).toSubgroup.index ≤ B ^ n) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ n, log (ι.envelope (U n)).d ≤ a * (n + 1) := by
  let d := Module.finrank ℚ F
  have hd : 1 ≤ d := Module.finrank_pos
  let c := max d B
  have hc : 1 ≤ c := hd.trans (le_max_left ..)
  refine ⟨log ((c : ℝ) ^ d), Real.log_nonneg (one_le_pow₀ (by exact_mod_cast hc)), fun n => ?_⟩
  have hi : (U n).toSubgroup.index * d ≤ c ^ (n+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul ((hb n).trans (Nat.pow_le_pow_left (le_max_right d B) _))
      (le_max_left ..)
  have he : (ι.envelope (U n)).d ≤ (c^d)^(n+1) := by
    rw [pow_right_comm]
    exact (ι.d_envelope_le _ (hu n)).trans (Nat.pow_le_pow_left hi d)
  rw [mul_comm, ← Nat.cast_add_one, ← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast Module.finrank_pos) (by exact_mod_cast he)

variable {K K' : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [NontriviallyNormedField K'] [LocalFld K'] [IsUltrametricDist K']
    {R : Rows (AbsGal F) K} {R' : Rows (AbsGal F) K'}
    {T : Set (FinPlace F)}

public theorem Fit.tower (h : Fit R T) (h' : Fit R' T) :
    Nonempty (Tower ι (fun n g g' => R.Congr n g g' ∧ R'.Congr n g g') T) := by
  classical
  let U n := R.kernel n ⊓ R'.kernel n
  have hu (n) : (U n).toSubgroup.Normal := by
    change ((R.kernel n).toSubgroup ⊓ (R'.kernel n).toSubgroup).Normal
    infer_instance
  let S := {w : FinPlace F |
    w.absRamIdx = 1 ∧ R.rep.UnramifiedAt w ∧ R'.rep.UnramifiedAt w}
  have hf : Sᶜ.Finite := by
    change ∀ᶠ w in cofinite, w ∈ S
    filter_upwards [almost_every_ramIdx (algebraMap ℚ F), h.ram, h'.ram] with w hw h₁ h₂
    rw [ramIdxOf_algebraMap, ramIdx_rat] at hw
    exact ⟨hw, h₁, h₂⟩
  refine ⟨{
    finite := h.finite
    nonempty := h.nonempty
    L n := ι.envelope (U n)
    mono := fun _ _ e => ι.envelope_antitone
      (inf_le_inf (R.antitone_kernel e) (R'.antitone_kernel e))
    over _ := ι.of_le_envelope _
    growth := ?_
    fine := ?_
    bad := (hf.image FinPlace.p).toFinset
    good := ?_
    clear := ?_ }⟩
  · obtain ⟨a, ha⟩ := R.index_kernel
    obtain ⟨b, hb⟩ := R'.index_kernel
    refine envelope_growth ι U hu (a*b) ?_
    intro n
    rw [mul_pow]
    exact Subgroup.index_inf_le.trans (Nat.mul_le_mul (ha n) (hb n))
  · intro n g g' he
    rw [Rows.congr_iff_kernel, Rows.congr_iff_kernel]
    change g⁻¹ * g' ∈ U n
    apply ι.mem_of_galMap_mem
    rw [← GField.proj_eq_one]
    change label ι _ (g⁻¹ * g') = 1
    rw [map_mul, map_inv, he, inv_mul_cancel]
  · intro v hv him
    obtain ⟨w, hw, he⟩ := (Set.Finite.mem_toFinset _).mp him
    have hp : w.p.val = v.p.val := congrArg Subtype.val he
    exact hw ⟨(h.good v hv w hp).1, (h.good v hv w hp).2, (h'.good v hv w hp).2⟩
  · intro n p hp
    have clean (w) (hw : w.p = p) : w ∈ S := by
      by_contra hn
      exact hp ((Set.Finite.mem_toFinset _).mpr ⟨w, hn, hw⟩)
    apply ι.unram_envelope _ (hu n)
    · rw [ι.unram_normal_iff]
      intro w hw
      rw [ramIdx_rat]
      exact (clean w (by rw [← p_restrict w (algebraMap ℚ F), hw, p_ratEquiv_symm])).1
    · intro w hw σ hσ
      obtain ⟨_, ha, hb⟩ := clean w (hw.trans (p_ratEquiv_symm _))
      exact ⟨R.ker_act_le n (ha σ hσ), R'.ker_act_le n (hb σ hσ)⟩

end WeightMonodromy.Vertical
end OAI.NumberTheory.Langlands
