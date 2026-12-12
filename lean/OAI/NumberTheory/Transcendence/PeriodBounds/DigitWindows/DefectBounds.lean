module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Diagram
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DigitIndices
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Basic

/-!
# Self-defect budgets

*Arithmetic estimates* §10.1. A finite-error version of being an object in
a cap bracket (not requiring macroscopic bounds on the wire itself).
Still songs and platter budgets.
Building on D, LimitStates; arguments closely following those files,
e.g. adapting `LimitStates.Grade` for `Tame.grade`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit
namespace Arena

variable [Digit] {A : Arena} {X : Type} [AddCommGroup X]

structure Tame (l u ε : ℝ) (x : A X) : Prop where
  caps : Caps l u x
  self_id : defect id x x ≤ ε
  self_neg : defect Neg.neg x x ≤ ε

namespace Tame

variable {l u ε η : ℝ} {x : A X}

lemma mono (h : Tame l u ε x) (hle : ε ≤ η) :
    Tame l u η x := ⟨h.caps, h.self_id.trans hle, h.self_neg.trans hle⟩

variable [Facts]

lemma anchor [Alphabet X] {b : ℝ} (hl : l ≤ b) (hu : b ≤ u) (hε : 0 ≤ ε) :
    Tame l u ε (A.anchor X b) :=
  ⟨caps_anchor _ hl hu,
   le_trans (defect_eq_zero_of_caps id (lower_anchor A b) (upper_anchor A b)).le hε,
   le_trans (defect_eq_zero_of_caps _ (lower_anchor A b) (upper_anchor A b)).le hε⟩

lemma displacement_id (h : Tame l u ε x) (hl : l ≤ u) :
    displacement id x x ^ 2 ≤ 2 * (u-l) * ε :=
  (displacement_sq_le _ h.caps.lower h.caps.upper hl).trans
    (mul_le_mul_of_nonneg_left h.self_id (by linarith))

lemma displacement_neg (h : Tame l u ε x) (hl : l ≤ u) :
    displacement Neg.neg x x ^ 2 ≤ 2 * (u-l) * ε :=
  (displacement_sq_le _ h.caps.lower h.caps.upper hl).trans
    (mul_le_mul_of_nonneg_left h.self_neg (by linarith))

lemma shift (h : Tame l u ε x) (s : ℝ) :
    Tame (l+s) (u+s) ε (A.shift x s) :=
  ⟨h.caps.shift s, (defect_shift ..).le.trans h.self_id, (defect_shift ..).le.trans h.self_neg⟩

lemma run (h : Tame l u ε x) {Y : Type} [AddCommGroup Y] (e : X ≃+ Y) :
    Tame l u ε (run e.toEquiv x) := by
  refine ⟨h.caps.run e, ?_, ?_⟩
  · rw [defect_run, defect_run_target,
      show (fun p => e.symm (id (e.toEquiv p))) = id by ext; simp]
    exact h.self_id
  · rw [defect_run, defect_run_target,
      show (fun p => e.symm (-e.toEquiv p)) = Neg.neg by ext; simp]
    exact h.self_neg

lemma packPi {J : Type} [Fintype J] {Y : J → Type} [∀ j, AddCommGroup (Y j)]
    (hl : l ≤ u) {x : ∀ j, A (Y j)} {e : J → ℝ}
    (h : ∀ j, Tame l u (e j) (x j)) :
    Tame l u (∑ j, e j) (packPi x) :=
  ⟨Caps.packPi hl (fun j => (h j).caps),
   (defect_packPi (fun _ => id) x x).le.trans (Finset.sum_le_sum fun j _ => (h j).self_id),
   (defect_packPi (fun _ => Neg.neg) x x).le.trans (Finset.sum_le_sum fun j _ => (h j).self_neg)⟩

lemma grade (h : Tame l u ε x) {Q K : Type} [AddCommGroup Q] [AddCommGroup K]
    {c : X ≃ Q × K} (hc : GoodChart c) :
    Tame l u ε (gradeQ c x) ∧ Tame l u ε (gradeK c x) := by
  have hi : Triangular c c id id id :=
    hc.triangular hc (.id _) id id (by simp) (by simp)
  have hn : Triangular c c Neg.neg Neg.neg Neg.neg :=
    hc.triangular hc (-AddMonoidHom.id _) Neg.neg Neg.neg (by simp) (by simp)
  have hi' := (defect_grade hc hi h.caps.lower h.caps).trans h.self_id
  have hn' := (defect_grade hc hn h.caps.lower h.caps).trans h.self_neg
  exact ⟨⟨h.caps.gradeQ hc, (le_add_of_nonneg_right (defect_nonneg ..)).trans hi',
    (le_add_of_nonneg_right (defect_nonneg ..)).trans hn'⟩,
    ⟨h.caps.gradeK hc, (le_add_of_nonneg_left (defect_nonneg ..)).trans hi',
    (le_add_of_nonneg_left (defect_nonneg ..)).trans hn'⟩⟩

lemma eval (h : Tame l u ε x) {Y : Type} [AddCommGroup Y] (p : DigitWindows.Pattern X Y) :
    Tame l u ε (p.eval x) :=
  ((h.grade p.good_left).2.grade p.good_right).1

end Tame
end Arena

namespace DigitWindows

open Filter Topology OAI.NumberTheory.Transcendence.Schanuel.MovingFlags LimitStates

/-- Smallness in macroscopic length units. -/
lemma small_iff {ι : Type*} {S : Scale ι} {K : LogScale S.U}
    (tr : S.Trace K) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    S.eval f = 0 ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in S.U, f i ≤ ε * Real.log (K.height i) := by
  rw [S.eval_eq_zero_iff]
  constructor
  · intro h ε he
    filter_upwards [h.eventually_le_const he] with i hi
    rwa [tr.weight, inv_mul_le_iff₀ (tr.log_pos i), mul_comm] at hi
  · intro h
    apply tendsto_order.2
    refine ⟨fun _ hb => .of_forall fun i =>
      hb.trans_le (mul_nonneg (tr.weight_pos i).le (hf i)), ?_⟩
    intro b hb
    obtain ⟨ε, he, he'⟩ := exists_between hb
    filter_upwards [h ε he] with i hi
    refine lt_of_le_of_lt ?_ he'
    rwa [tr.weight, inv_mul_le_iff₀ (tr.log_pos i), mul_comm]

/-- Smallness in macroscopic distance units. -/
lemma small_sq_iff {ι : Type*} {S : Scale ι} {K : LogScale S.U}
    (tr : S.Trace K) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    S.eval (fun i => f i ^ 2) = 0 ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in S.U, f i ≤ ε * √(Real.log (K.height i)) := by
  rw [small_iff tr (fun i => sq_nonneg _)]
  constructor
  · intro h ε he
    filter_upwards [h (ε^2) (by positivity)] with i hi
    rw [← sq_le_sq₀ (hf i) (by positivity), mul_pow, Real.sq_sqrt (tr.log_pos i).le]
    exact hi
  · intro h ε he
    filter_upwards [h (√ε) (by positivity)] with i hi
    rwa [← sq_le_sq₀ (hf i) (by positivity), mul_pow, Real.sq_sqrt he.le,
      Real.sq_sqrt (tr.log_pos i).le] at hi

lemma tame_iff [Digit] [Facts] {ι : Type*} {B : Batch ι} {K : LogScale B.U} (tr : B.Trace K)
    {X : ι → Type} [∀ i, AddCommGroup (X i)] {l u : ℝ} {x : Raw B X} :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in B.U, Tame l u (ε * Real.log (K.height i)) (x i)) ↔
      Raw.Caps l u x ∧ x.Live := by
  constructor
  · intro h
    have hc : Raw.Caps l u x := (h _ one_pos).mono fun i hi => hi.caps
    exact ⟨hc, ⟨_, _, hc⟩,
      (small_iff tr (fun i => defect_nonneg ..)).mpr
        (fun ε he => (h ε he).mono fun i hi => hi.self_id),
      (small_iff tr (fun i => defect_nonneg ..)).mpr
        (fun ε he => (h ε he).mono fun i hi => hi.self_neg)⟩
  · rintro ⟨hc, h⟩ ε he
    filter_upwards [hc, (small_iff tr (fun i => defect_nonneg ..)).mp h.self_id ε he,
      (small_iff tr (fun i => defect_nonneg ..)).mp h.self_neg ε he] with i c I N
    exact ⟨c, I, N⟩

end DigitWindows

namespace HodgeBounds

variable [Digit] {B : Type} {I : B → Type}

/-- Every seed including arbitrary SectorChart and Region. -/
def BlockStates.Still (T ε : ℝ) {R : B → ℕ → Type} {A : Arena} (song : BlockStates I R A) : Prop :=
  ∀ b r g, Tame 0 T ε (song b r g)

section
variable {R : B → ℕ → Type} {A : Arena} {T ε : ℝ}
  {song : BlockStates I R A} {X : Type} [AddCommGroup X] [Facts]

lemma BlockStates.Still.emit [Alphabet X] (h : song.Still T ε)
    (hT : 0 ≤ T) (hε : 0 ≤ ε) (f : Feed I R X) :
    Tame 0 T ε (f.emit T song) := by
  cases f with
  | anchor hot =>
    cases hot
    · exact Tame.anchor le_rfl hT hε
    · exact Tame.anchor hT le_rfl hε
  | seed b r g e => exact (h b r g).run e

lemma BlockStates.Still.source (h : song.Still T ε)
    (hT : 0 ≤ T) (hε : 0 ≤ ε) (s : Sources I R) :
    Tame 0 T (Nat.card s.J * ε) (s.emit T song) := by
  let := Fintype.ofFinite s.J
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Tame.packPi hT (fun j => h.emit hT hε (s.feed j))

lemma BlockStates.Still.sample (h : song.Still T ε)
    (hT : 0 ≤ T) (hε : 0 ≤ ε) (p : SampleProduct I R X) :
    Tame 0 T (Nat.card p.src.J * ε) (p.sample T song) :=
  (h.source hT hε p.src).eval p.pat

end

open Filter LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

variable {ι : Type*} {R : ι → B → ℕ → Type}
  {X : ι → Type} [∀ i, AddCommGroup (X i)]

/-- The size conditions, eventually. -/
def CompactPlatter (L : Filter ι) (k : ι → ℝ)
    (p : ∀ i, SampleProduct I (R i) (X i)) : Prop :=
  ∃ N, ∀ᶠ i in L, (p i).src.Fits N (k i)

lemma CompactPlatter.narrow {S : Scale ι} {K : LogScale S.U} {p : ∀ i, SampleProduct I (R i) (X i)}
    [∀ i, Alphabet (X i)]
    (hp : CompactPlatter S.U K.height p) (tr : S.Trace K) : S.Narrow X := by
  obtain ⟨N,h⟩ := hp
  refine ⟨(N:ℝ)*N, ?_⟩
  filter_upwards [h] with i hi
  rw [tr.weight, inv_mul_le_iff₀ (tr.log_pos i), mul_comm]
  exact (p i).pat.width_le.trans (hi.width_le (tr.one_lt i).le)

variable {L : Filter ι} {k : ι → ℝ} {p : ∀ i, SampleProduct I (R i) (X i)} {T : ℝ} [Facts]

lemma CompactPlatter.tame (hp : CompactPlatter L k p) (hk : ∀ᶠ i in L, 1 ≤ k i) (hT : 0 ≤ T)
    {A : ι → Arena} {song : ∀ i, BlockStates I (R i) (A i)}
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, (song i).Still T (ε * Real.log (k i))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L,
      Tame 0 T (ε * Real.log (k i)) ((p i).sample T (song i)) := by
  obtain ⟨N,h⟩ := hp
  intro ε he
  filter_upwards [hs (ε/((N:ℝ)+1)) (by positivity), h, hk] with i still fits large
  refine (still.sample hT (mul_nonneg (by positivity) (Real.log_nonneg large)) (p i)).mono ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg large)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr fits.card).trans (by simp)) he.le

lemma compact_sample {A : Batch ι} {K : LogScale A.U} (tr : A.Trace K)
    (hp : CompactPlatter A.U K.height p) (hT : 0 ≤ T)
    {song : ∀ i, BlockStates I (R i) (A.arena i)}
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in A.U, (song i).Still T (ε * Real.log (K.height i))) :
    let x : Raw A X := fun i => (p i).sample T (song i)
    Raw.Caps 0 T x ∧ x.Live :=
  (DigitWindows.tame_iff tr).mp (hp.tame (.of_forall fun i => (tr.one_lt i).le) hT hs)

end HodgeBounds

end OAI.NumberTheory.Transcendence.PeriodBounds
