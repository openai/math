module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Archive
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Two archive endgames

Here we reduce `ClashAPI` to bounds at a specified run with
tolerance tending to zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
open Filter Topology

namespace Run.Bits

variable {t : Run}

lemma tendsto_val (d : t.Bits) :
    Tendsto (fun n => (d.count n : ℝ) / (t.s n).b) t.u.f (𝓝 d.val) := by
  have h (n) : (d.count n : ℝ) / (t.s n).b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast d.le n) (by positivity)⟩
  obtain ⟨_, _, lim⟩ :=
    isCompact_Icc.ultrafilter_le_nhds _ (le_principal_iff.mpr (Ultrafilter.mem_map.mpr
      (show ∀ᶠ n in t.u.ultra, _ from Eventually.of_forall h)))
  exact tendsto_nhds_limUnder ⟨_, lim⟩

end Run.Bits

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]
  {r : Rules p A} {B : Blocks p} {t : Run} {i : Fin B.r} {J : ℕ}

namespace Archive

/-- A test for each stage: terminal analytic challenge using coefficients Θ,
versus center challenge `C`. -/
def Tests {Z : Type} (r : Rules p A) (t : Run) (i : Fin B.r)
    (Θ : ℕ → Matrix B.X Z A) (ε : ℕ → ℝ)
    (C : ℕ → Reply A B Z → Prop) : Prop :=
  ∀ᶠ n in t.u.f,
    r.can (t.s n) (r.Terminal B (t.s n) (ε n) i (Θ n)) (C n)

/-- W endgame. -/
def WBound (_ : Archive r B t i 0) : Prop :=
  ∀ (_hw : ∀ n, (t.s n).kx = (t.s n).ky)
    (d : t.Bits) (_hd : ∀ᶠ n in t.u.f, d.count n ≤ (t.s n).kx)
    (ε : ℕ → ℝ) (_hε : Tendsto ε t.u.f (𝓝 0)),
    Tests r t i (fun _ => 1) ε (fun n => r.CenterW B (t.s n) (ε n) (d.count n)) →
    d.val ≤ 0

/-- E endgame. -/
def EBound (_ : Archive r B t i J) : Prop :=
  ∀ (Θ : ℕ → Matrix B.X (Fin J) A) (d : t.Bits)
    (ε : ℕ → ℝ) (_hε : Tendsto ε t.u.f (𝓝 0)),
    (∀ a, Tests r t i Θ ε (fun n => r.CenterE B (t.s n) (ε n) a (d.count n))) →
    (J : ℝ) * d.val ≤ B.r * B.s * (1 - t.xBits.val)

private lemma diagonal (t : Run) {I : Type} [Finite I] {P : ℝ → ℕ → I → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in t.u.f, ∃ i, P ε n i) :
    ∃ (ε : ℕ → ℝ) (i : I), Tendsto ε t.u.f (𝓝 0) ∧ ∀ᶠ n in t.u.f, P (ε n) n i := by
  obtain ⟨e, -, ep, ez⟩ := exists_seq_strictAnti_tendsto' (by norm_num : (0 : ℝ) < 1)
  obtain ⟨f, hf, good⟩ := t.u.diagonal (fun n => h (e n) (ep n).1)
  obtain ⟨i, hi⟩ := frequently_exists.mp
    (good.mono (fun n h => h _ le_rfl)).frequently
  exact ⟨_, i, ez.comp hf, Ultrafilter.frequently_iff_eventually.mp hi⟩

private lemma bits (t : Run) {d : ℕ → ℕ}
    (hd : ∀ᶠ n in t.u.f, d n ≤ (t.s n).b) :
    ∃ D : t.Bits, ∀ᶠ n in t.u.f, d n = D.count n :=
  ⟨⟨_, fun _ => min_le_right _ _⟩, hd.mono (fun _ h => (min_eq_left h).symm)⟩

theorem clash (a : Arsenal) (r : Rules p A)
    (arch : ∀ (B : Blocks p) (t : Run), a B t → Archived r B t)
    (wb : ∀ {B : Blocks p} {t i} (s : Archive r B t i 0), s.WBound)
    (eb : ∀ {B : Blocks p} {t i J} (s : Archive r B t i J), s.EBound) :
    ClashAPI a r where
  w B t h hw δ hδ bad := by
    unfold Rules.ChallengeW at bad
    obtain ⟨ε, i, hε, hi⟩ := diagonal t bad
    obtain ⟨d, hd⟩ := t.u.eventually_exists.mp hi
    obtain ⟨D, hD⟩ := bits t (hd.mono (fun _ hn => hn.2.1.trans (t.xBits.le _)))
    obtain ⟨s⟩ := arch B t h i 0
    have lo : δ ≤ D.val := by
      refine ge_of_tendsto D.tendsto_val ?_
      filter_upwards [hd, hD] with n hn hDn
      rw [← hDn]
      exact (le_div_iff₀ (Nat.cast_pos.mpr (t.s n).b_pos)).mpr hn.1
    refine hδ.not_ge (lo.trans (wb s hw D ?_ ε hε ?_))
    · filter_upwards [hd, hD] with n hn hDn
      rw [← hDn]
      exact hn.2.1
    · filter_upwards [hd, hD] with n hn hDn
      rw [← hDn]
      exact hn.2.2
  e B t h J δ hδ bad := by
    unfold Rules.ChallengeE at bad
    obtain ⟨ε, i, hε, hi⟩ := diagonal t bad
    obtain ⟨d, hd⟩ := t.u.eventually_exists.mp hi
    obtain ⟨Θ, test⟩ := t.u.eventually_exists.mp hd
    obtain ⟨D, hD⟩ := bits t (test.mono (fun _ hn => hn.1))
    obtain ⟨s⟩ := arch B t h i J
    have hi : (J : ℝ) * D.val ≤ B.r * B.s * (1 - t.xBits.val) :=
      eb s Θ D ε hε fun a => by
        filter_upwards [test, hD] with n hn hDn
        rw [← hDn]
        exact hn.2.2 a
    have lo : δ + B.r * B.s * (1 - t.xBits.val) ≤ (J : ℝ) * D.val := by
      refine le_of_tendsto_of_tendsto
        (((t.xBits.tendsto_val.const_sub 1).const_mul _).const_add _)
        (D.tendsto_val.const_mul _) ?_
      filter_upwards [test, hD] with n hn hDn
      have hp : 0 < ((t.s n).b : ℝ) := Nat.cast_pos.mpr (t.s n).b_pos
      rw [← hDn, ← mul_div_assoc, le_div_iff₀ hp, add_mul, mul_assoc, sub_mul,
        one_mul, div_mul_cancel₀ _ hp.ne']
      exact hn.2.1
    exact (lt_add_of_pos_left _ hδ).not_ge (lo.trans hi)

/-! ### Interface to the trip -/

open Board

variable (s : Archive r B t i J) {Z : Type}

def pot (B : Blocks p) (t : Run) : ℝ :=
  B.r * B.s * (1 - t.xBits.val) + Static.value (t := t) B .suffix

def target (B : Blocks p) (t : Run) : ℝ :=
  (B.s : ℝ) + 1 - B.s * t.yBits.val

def echo (l : s.reel.L) (Q : ℕ → Matrix B.U B.Y A) :
    s.reel.Series (Matrix B.U B.X A) :=
  fun n m => Q n * r.row i (s.reel.shift l n * s.reel.label n m)

/-- A trial point pairs well against static rays and terminal tests.
This is just `Archive.x` in W. In E, for each positive tolerance we'll
trip to such a point via a pair of opposite rays. -/
structure Trial (z : Z ↪ B.Ax J) [Fintype Z]
    (Θ : ℕ → Matrix B.X Z A) (η : ℝ) (x : s.D.S) : Prop where
  allowed : Allowed z
  norm : dist x 0 ^ 2 ≤ pot B t
  static (l a) : Static.value B a - η ≤ pairing x (s.D.staticRay l a)
  cap (l) (Q : ℕ → Matrix B.U B.Y A) :
    target B t - η ≤ pairing x
      (s.D.cap l z (fun n _ => Q n) (fun n m => s.echo l Q n m * Θ n))

lemma trial : s.Trial (B.ix J) (fun _ => 1) 0 s.x where
  allowed a := ⟨fun _ => Sum.inl_ne_inr, fun _ => Sum.inl_ne_inr⟩
  norm := s.budget
  static l a := by rw [sub_zero]; exact s.initial ..
  cap l Q := by
    simp only [sub_zero, Matrix.mul_one]
    exact s.start l Q

variable {s} [Fintype Z] {z : Z ↪ B.Ax J} {Θ : ℕ → Matrix B.X Z A} {η : ℝ}
  {x : s.D.S}

lemma Trial.grade_norm (hx : s.Trial z Θ η x) :
    dist (s.grade x) 0 ^ 2 ≤ pot B t :=
  (s.norm_grade x).trans hx.norm

lemma Trial.grade_static (hx : s.Trial z Θ η x) (l a) :
    Static.value B a - η ≤ pairing (s.grade x) (s.E.staticRay l a) :=
  (hx.static ..).trans (s.static_grade ..)

lemma Trial.grade_cap (hx : s.Trial z Θ η x)
    {ε : ℕ → ℝ} (hε : Tendsto ε t.u.f (𝓝 0)) {C : ℕ → Reply A B Z → Prop}
    (test : Tests r t i Θ ε C) :
    ∃ (l : s.reel.L) (w : ℕ → Reply A B Z),
      (∀ᶠ n in t.u.f, C n (w n)) ∧
      target B t - η ≤ pairing (s.grade x) (s.E.cap l z
        (fun n m => (w n).y (s.reel.label n m)) (fun n m => (w n).z (s.reel.label n m))) := by
  obtain ⟨l, l', v, w, done, pair⟩ := s.jensen z hx.allowed _ C test x
  obtain ⟨Q, hQ⟩ := t.u.eventually_exists.mp (done.mono fun _ h => h.1)
  refine ⟨l', w, done.mono (fun _ h => h.2.1), (hx.cap l Q).trans (pair ε hε _ _ ?_)⟩
  filter_upwards [done, hQ] with n hn hQn m
  rw [echo, ← hn.2.2]
  exact hQn _

end Archive

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
