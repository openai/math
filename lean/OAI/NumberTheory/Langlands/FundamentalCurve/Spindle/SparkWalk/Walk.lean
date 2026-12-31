module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.SparkWalk.Odds
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Stopped packet walk

Proof Result from Start, part of Spindle alignment arrays, cf.
P2, line 2268ff and stopping/rounding argument cited there.

1. Repeat scaled C n² times, switching to D on hitting an energy barrier.
   Use conditional moments and Chebyshev; retain proportion p ∈ [1/2, 1].
2. Coin lemma to round labels adapted to dyadic mesh.
3. Calibrate p away (both-block rescaling before rounding) and limit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.SparkWalk

open Filter Topology

variable {B : Bank} {C D : Card}

section Run

lemma quart (x y : ℝ) (h : |y| ≤ 1) :
    (x+y)^4 ≤ x^4 + (4*x^3)*y + (8*x^2+3)*y^2 := by
  have hy : 0 ≤ 1 - y^2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg y]
  linear_combination 2*sq_nonneg (x*y - y^2) + 3*y^2*hy

lemma cond_quart (h : D.Legal) (x : ℝ) {j} (hu : ∀ i, |D.g i j| ≤ 1) {s : ℝ}
    (hs : D.gpow j 2 ≤ s) :
    D.avg (fun i => (x + D.g i j)^4) ≤ x^4 + (8*x^2+3)*s := by
  apply (avg_mono h (fun i => quart x _ (hu i))).trans
  rw [avg_add, avg_add, avg_const h, avg_mul, avg_mul, h.g, mul_zero, add_zero]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by positivity))

lemma quart_tree {d : C.Ω → Card} (h : C.Legal) (hd : ∀ i, (d i).Legal)
    {j} {s M : ℝ} (hs : 0 ≤ s)
    (hu : ∀ i z, |(d i).g z j| ≤ 1) (hv : ∀ i, (d i).gpow j 2 ≤ s)
    (hg : C.gpow j 2 ≤ M) :
    (C.tree d).gpow j 4 ≤ C.gpow j 4 + (8*M+3)*s := by

  rw [Card.gpow, tower]
  apply (avg_mono h (fun i => cond_quart (hd i) (C.g i j) (hu i) (hv i))).trans
  rw [avg_add, avg_mul', avg_add, avg_mul, avg_const h]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hg (by norm_num)) le_rfl) hs)

/-- Energy barrier, active if ≤ 6M. -/
def cost (p : Triple) := p 0^2 + p 1^2 + p 2^2

lemma cost_bound (p : Triple) : ‖p‖ ≤ cost p + 1 := by
  rw [pi_norm_le_iff_of_nonneg (by unfold cost; positivity)]
  intro j
  rw [Real.norm_eq_abs]
  have : p j^2 ≤ cost p := by
    fin_cases j
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
    · exact le_add_of_nonneg_left (by positivity)
  nlinarith [sq_abs (p j), sq_nonneg (|p j|-1)]

lemma active (h : C.Legal) {M s : ℝ} (hM : 0 < M) (hs : 0 ≤ s)
    (ht : ∀ j, C.tpow j 2 ≤ M) :
    s/2 ≤ C.avg (fun i => if cost (C.t i) ≤ 6*M then s else 0) := by
  have ec : C.avg (fun i => cost (C.t i)) ≤ 3*M := by
    unfold cost
    rw [avg_add, avg_add, show 3*M=M+M+M by ring]
    exact add_le_add (add_le_add (ht _) (ht _)) (ht _)

  have per i : s*(6*M) ≤ s*cost (C.t i) +
      (if cost (C.t i) ≤ 6*M then s else 0)*(6*M) := by
    split
    · exact le_add_of_nonneg_left (by unfold cost; positivity)
    · rename_i hi
      rw [zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (not_le.mp hi).le hs
  have avg := avg_mono h per
  rw [avg_const h, avg_add, avg_mul, avg_mul'] at avg
  apply le_of_mul_le_mul_right _ (show 0 < 6*M by positivity)
  linear_combination avg + s*ec

structure Tight (M : ℝ) (C : Card) : Prop where
  g (j) : C.gpow j 2 ≤ M
  t (j) : C.tpow j 2 ≤ M

structure Small (M : ℝ) (C : Card) : Prop extends Tight M C where
  gnorm (i) : ‖C.g i‖ ≤ 1
  tnorm (i) : ‖C.t i‖ ≤ 1

structure Lap (B : Bank) (E : Card) (M u : ℝ) (C : Card) : Prop extends Tight (u*M) C where
  holds : Holds B C
  like : ∃ p ∈ Set.Icc (u/2) u, Like C p E
  fourth (j) : C.gpow j 4 ≤ u*((8*M+3)*M)
  bound (i) : ‖C.t i‖ ≤ 6*M+2

variable {A E : Card} {M s u : ℝ}

lemma lap_zero (h : OpenBank B) (hM : 0 < M) (he : Holds B E) :
    Lap B E M 0 (E.scale 0 0) where
  g j := by simp [gpow_scale]
  t j := by simp [tpow_scale]
  holds := he.scale h le_rfl le_rfl
  like := ⟨0^2, by simp, Like.scale ..⟩
  fourth j := by simp [gpow_scale]
  bound i := by simp only [Card.scale, zero_smul, norm_zero]; positivity

lemma lap_step (h : OpenBank B) (hM : 0 < M) (hu : u ≤ 1) (hs : 0 ≤ s)
    (ha : Small (s*M) A) (hd : Small (s*M) D) (hf : D.Back) (he : Like A s E)
    {Y} (hy : Y ∈ B) (hya : A ∈ Y) (hyd : D ∈ Y)
    (hc : Lap B E M u C) :
    ∃ C', Lap B E M (u+s) C' := by
  let d i := if cost (C.t i) ≤ 6*M then A else D
  let q i := if cost (C.t i) ≤ 6*M then s else 0
  have yd (i) : d i ∈ Y := by unfold d; split <;> assumption
  have sd (i) : Small (s*M) (d i) := by unfold d; split <;> assumption
  have ld (i) := h.legal _ hy _ (yd i)
  have lc := hc.holds.legal h
  have uM : u*M ≤ M := mul_le_of_le_one_left hM.le hu
  refine ⟨C.tree d, ⟨⟨?_, ?_⟩, hc.holds.tree h hy yd, ?_, ?_, ?_⟩⟩

  · intro j
    rw [g2_tree ld, add_mul]
    exact add_le_add (hc.g j) (avg_le lc fun i => (sd i).g j)
  · intro j
    rw [t2_tree ld, add_mul]
    exact add_le_add (hc.t j) (avg_le lc fun i => (sd i).t j)
  · obtain ⟨p, ⟨pl, pr⟩, hp⟩ := hc.like
    have l : s/2 ≤ C.avg q := active lc hM hs (fun j => (hc.t j).trans uM)
    have r : C.avg q ≤ s := avg_le lc fun i => by unfold q; split; exact le_rfl; exact hs
    refine ⟨p+C.avg q, ⟨by rw [add_div]; exact add_le_add pl l, add_le_add pr r⟩,
      hp.tree ld (fun i => ?_)⟩
    unfold d q
    split
    · exact he
    · exact Like.back hf (h.legal _ hy _ hyd) _
  · intro j
    apply (quart_tree lc ld (mul_nonneg hs hM.le)
      (fun i z => (norm_le_pi_norm _ j).trans ((sd i).gnorm z)) (fun i => (sd i).g j)
      ((hc.g j).trans uM)).trans
    linear_combination hc.fourth j
  · refine tip_induct fun i j => (norm_add_le (C.t i) ((d i).t j)).trans ?_
    by_cases hi : cost (C.t i) ≤ 6*M
    · linarith [cost_bound (C.t i), (sd i).tnorm j]
    · have z : (d i).t = 0 := by unfold d; rw [ite_eq_right hi]; exact hf.t
      simpa [z] using hc.bound i

lemma tight_small (hc : Tight M C) :
    ∀ᶠ n : ℕ in atTop, Small ((n : ℝ)⁻¹ ^ 2 * M) (C.scale (n : ℝ)⁻¹ (n : ℝ)⁻¹) := by
  have unit (p : Triple) : ∀ᶠ n : ℕ in atTop, ‖(n : ℝ)⁻¹ • p‖ ≤ 1 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖p‖)]
      with n hn
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_le_iff₀ ((norm_nonneg p).trans_lt hn), mul_one]
    exact hn.le
  filter_upwards [eventually_all.mpr (fun i => unit (C.g i)),
    eventually_all.mpr (fun i => unit (C.t i))] with n hg ht
  refine ⟨⟨fun j => ?_, fun j => ?_⟩, hg, ht⟩
  · rw [gpow_scale]; exact mul_le_mul_of_nonneg_left (hc.g j) (sq_nonneg _)
  · rw [tpow_scale]; exact mul_le_mul_of_nonneg_left (hc.t j) (sq_nonneg _)

/-- Stop. -/
lemma run (h : OpenBank B) (hM : 0 < M)
    (he : Tight M E) (hd : Tight M D) (hf : D.Back)
    {X} (hx : X ∈ B) (hxe : E ∈ X) (hxd : D ∈ X) :
    ∃ C, Lap B E M 1 C := by
  obtain ⟨n, ⟨ha, hg⟩, hn⟩ :=
    (((tight_small he).and (tight_small hd)).and (eventually_gt_atTop 0)).exists
  let a := (n : ℝ)⁻¹
  have ha0 : 0 ≤ a := by unfold a; positivity
  obtain ⟨Y, hy, f⟩ := h.scale _ hx a a ha0 ha0
  have go (k : ℕ) (hk : k*a^2 ≤ 1) : ∃ C, Lap B E M (k*a^2) C := by
    induction k with
    | zero => rw [Nat.cast_zero, zero_mul]; exact ⟨_, lap_zero h hM ⟨_, hx, hxe⟩⟩
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul] at hk ⊢
      have hk' := (le_add_of_nonneg_right (sq_nonneg _)).trans hk
      obtain ⟨C, hc⟩ := ih hk'
      exact lap_step h hM hk' (sq_nonneg _) ha hg (back_scale hf a a)
        (Like.scale E a) hy (f _ hxe) (f _ hxd) hc
  have hn' : ((n^2:ℕ):ℝ)*a^2 = 1 := by
    rw [Nat.cast_pow, ← mul_pow]
    simp [a, hn.ne']
  simpa only [hn'] using go (n^2) hn'.le

end Run

section Grid

lemma coin_scale (j : Fin 3) {a : ℝ} (h : Move C (Pi.single j a)) (b : ℝ) :
    Move (C.scale b b) (Pi.single j (b*a)) := by
  constructor
  · simp [Card.scale, h.g]; rfl
  · simp [Card.scale, h.e]
  · simp [Card.scale, h.v]
  · simp [Card.scale, h.w]
  · intro i
    have key : b • (Pi.single j a : Triple) = Pi.single j (b*a) := by
      ext k; simp [Pi.single_apply]
    change b • C.t i = _ ∨ b • C.t i = _
    rcases h.t i with t | t <;> simp [t, key]

lemma Like.coin (j : Fin 3) {a : ℝ} (h : Move C (Pi.single j a))
    (lc : C.Legal) (E : Card) : Like C 0 E := by
  have rd (i) : det (C.t i) = 0 := by
    rcases h.t i with t | t <;> rw [t] <;> fin_cases j <;> simp [det]
  constructor <;> simp [h.g, h.e, h.v, h.w, Card.cross, diag_zero, Card.dt, rd, avg_const lc]

/-- Can achieve predicate coordinatewise with proportional ledger
and bounded fourth moment. -/
def Achieve (B : Bank) (E : Card) (p K : ℝ) (P : Fin 3 → ℝ → Prop) : Prop :=
  ∃ C, Holds B C ∧ Like C p E ∧ (∀ j, C.gpow j 4 ≤ K) ∧ ∀ i j, P j (C.t i j)

variable {E : Card} {p K a : ℝ}

lemma toss (h : OpenBank B) (ha : 0 ≤ a) (j : Fin 3)
    {P Q : Fin 3 → ℝ → Prop} (hp : Achieve B E p K P)
    (hj : ∀ x, P j x → Q j x ∨ (Q j (x+a) ∧ Q j (x-a)))
    (hk : ∀ k ≠ j, Q k = P k) :
    Achieve B E p K Q := by
  obtain ⟨C, hc, he, hK, hP⟩ := hp
  obtain ⟨X, hX, ⟨U, hU, hu⟩, ⟨V, hV, hv⟩⟩ := h.coin j
  obtain ⟨Y, hY, f⟩ := h.scale X hX a a ha ha
  have exists_d (i) : ∃ D ∈ Y, ∃ b, Move D (Pi.single j b) ∧
      Q j (C.t i j + b) ∧ Q j (C.t i j - b) := by
    rcases hj _ (hP i j) with t | t
    · have u : Move U (Pi.single j 0) := by simpa using hu
      exact ⟨_, f _ hU, 0, by simpa only [mul_zero] using coin_scale j u a, by simpa⟩
    · exact ⟨_, f _ hV, a, by simpa using coin_scale j hv a, t⟩
  choose d yd hd using exists_d
  choose b mv good using hd
  have ld (i) := h.legal _ hY _ (yd i)
  refine ⟨C.tree d, hc.tree h hY yd, ?_, ?_, ?_⟩
  · simpa [avg_const (hc.legal h)] using he.tree ld (fun i => Like.coin j (mv i) (ld i) E)

  · intro k
    rw [Card.gpow, tower]
    change C.avg (fun i => (d i).avg (fun z => (C.g i k + (d i).g z k)^4)) ≤ _
    simp only [(mv _).g, Pi.zero_apply, add_zero, avg_const (ld _)]
    exact hK k
  · refine tip_induct fun i z k => ?_
    change Q k (C.t i k + (d i).t z k)
    by_cases hkj : k = j
    · subst k
      rcases (mv i).t z with t|t
      · simpa [t] using (good i).1
      · simpa [t, sub_eq_add_neg] using (good i).2
    · rcases (mv i).t z with t|t <;> simpa [t, hkj, hk k hkj] using hP i k

lemma toss_all (h : OpenBank B) (ha : 0 ≤ a)
    {P Q : ℝ → Prop} (hp : Achieve B E p K fun _ => P)
    (hq : ∀ x, P x → Q x ∨ (Q (x+a) ∧ Q (x-a))) :
    Achieve B E p K fun _ => Q := by
  have go (s : Finset (Fin 3)) : Achieve B E p K fun j => if j ∈ s then Q else P := by
    induction s using Finset.induction with
    | empty => simpa using hp
    | @insert j s hj ih =>
      apply toss h ha j ih
      · simpa [hj] using hq
      · intro k hk; simp [hk]
  simpa using go Finset.univ

/-- Bound grows with the mesh size, but error doesn't. -/
def Grid (M ε d x : ℝ) : Prop :=
  |x| ≤ M+d ∧ ∃ z : ℤ, |z*d-x| ≤ ε

variable {M ε : ℝ}

lemma double (ha : 0 ≤ a) (x : ℝ) (hx : Grid M ε a x) :
    Grid M ε (2*a) x ∨ (Grid M ε (2*a) (x+a) ∧ Grid M ε (2*a) (x-a)) := by
  obtain ⟨h, z, hz⟩ := hx
  obtain ⟨y, hz'|hz'⟩ : ∃ y, z = 2*y ∨ z = 2*y+1 := ⟨z/2, by omega⟩
  · left
    subst z
    exact ⟨by linarith, y, by push_cast at hz; ring_nf at hz ⊢; exact hz⟩

  · right
    subst z
    rw [abs_le] at h
    refine ⟨⟨by rw [abs_le]; constructor <;> linarith, y+1, ?_⟩,
      ⟨by rw [abs_le]; constructor <;> linarith, y, ?_⟩⟩ <;>
      push_cast at hz ⊢ <;> ring_nf at hz ⊢ <;> exact hz

def mesh (n : ℕ) : ℝ := (1/2)^n

lemma mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

lemma finish_grid (h : OpenBank B) (n : ℕ)
    (hg : Achieve B E p K fun _ => Grid M ε (mesh n)) :
    Achieve B E p K fun _ => Grid M ε 1 := by
  induction n with
  | zero => simpa [mesh] using hg
  | succ n ih =>
    apply ih
    rw [show mesh n = 2*mesh (n+1) by unfold mesh; rw [pow_succ]; ring]
    exact toss_all h (mesh_pos _).le hg (double (mesh_pos _).le)

lemma init_grid (ha : 0 < a) {x : ℝ} (hx : |x| ≤ M) : Grid M a a x := by
  refine ⟨hx.trans (by linarith), ⌊x/a⌋, ?_⟩
  have l := (le_div_iff₀ ha).mp (Int.floor_le (x/a))
  have r := (div_lt_iff₀ ha).mp (Int.lt_floor_add_one (x/a))
  rw [abs_le]; constructor <;> linarith

lemma grid_label (hM : 0 ≤ M) {n : ℕ} {t : Triple}
    (hg : ∀ j, Grid M (mesh n) 1 (t j)) :
    ∃ m, isZ m ∧ ‖m‖ ≤ M+2 ∧ ‖m-t‖ ≤ mesh n := by
  choose z hz using (fun j => (hg j).2)
  simp only [mul_one] at hz
  have ε : mesh n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨fun j => z j, fun j => ⟨_, rfl⟩, ?_, ?_⟩
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    rw [Real.norm_eq_abs]
    have x := (hg j).1
    have y := (hz j).trans ε
    rw [abs_le] at x y ⊢
    constructor <;> linarith
  · rw [pi_norm_le_iff_of_nonneg (mesh_pos n).le]
    exact hz

/-- Pay in dyadic steps, preserving all costs and fourth moments. -/
lemma harden (h : OpenBank B) (n : ℕ) (hM : 0 ≤ M)
    (hc : Holds B C) (he : Like C p E)
    (hg : ∀ j, C.gpow j 4 ≤ K) (ht : ∀ i, ‖C.t i‖ ≤ M) :
    ∃ D, Holds B D ∧ Like D p E ∧ (∀ j, D.gpow j 4 ≤ K) ∧
      ∀ i, ∃ m, isZ m ∧ ‖m‖ ≤ M+2 ∧ ‖m-D.t i‖ ≤ mesh n := by

  have h₀ : Achieve B E p K fun _ => Grid M (mesh n) (mesh n) :=
    ⟨C, hc, he, hg, fun i j => init_grid (mesh_pos _) ((norm_le_pi_norm _ j).trans (ht i))⟩
  obtain ⟨D, h₁, h₂, h₃, h₄⟩ := finish_grid h n h₀
  exact ⟨D, h₁, h₂, h₃, fun i => grid_label hM (h₄ i)⟩

end Grid

section Yield

variable {E : Card} {p r M : ℝ}

lemma Like.trans (g : Like C r D) (h : Like D p E) : Like C (r*p) E where
  e x y := by rw [g.e, h.e, mul_assoc]
  v x := by rw [g.v, h.v, mul_assoc]
  w x := by rw [g.w, h.w, mul_assoc]
  cross x y := by rw [g.cross, h.cross, mul_assoc]
  dt := by rw [g.dt, h.dt, mul_assoc]

lemma mint (h : OpenBank B) (hr : 0 ≤ r) (hM : 0 < M) (he : Lap B E M 1 C) (n : ℕ) :
    ∃ D, Holds B D ∧ Like D r E ∧
      (∀ j, D.gpow j 4 ≤ (2*r)^2*((8*M+3)*M)) ∧
      (∀ i, ∃ m, isZ m ∧ ‖m‖ ≤ (2*r+1)*(6*M+2)+2 ∧ ‖m-D.t i‖ ≤ mesh n) := by
  obtain ⟨p, ⟨hp, _⟩, hl⟩ := he.like
  have hp0 : 0 < p := by linarith
  let a := Real.sqrt (r/p)
  have ha := Real.sqrt_nonneg (r/p)
  have sq' : a^2 = r/p := Real.sq_sqrt (by positivity)
  have a₂ : a^2 ≤ 2*r := by rw [sq', div_le_iff₀ hp0]; nlinarith
  have a₄ : a^4 ≤ (2*r)^2 := by
    rw [show a^4 = (a^2)^2 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) a₂ 2

  refine harden h n (by positivity) (he.holds.scale h ha ha) ?_ ?_ ?_
  · simpa only [sq', div_mul_cancel₀ _ hp0.ne'] using (Like.scale C a).trans hl
  · intro j
    rw [gpow_scale]
    have hh := he.fourth j
    rw [one_mul] at hh
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans
      (mul_le_mul_of_nonneg_right a₄ (by positivity))
  · intro i
    change ‖a • C.t i‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    have ah : a ≤ 2*r+1 := by nlinarith [sq_nonneg (a-1/2)]
    exact mul_le_mul ah (he.bound i) (norm_nonneg _) (by positivity)

lemma target_like {I J : Type} {L : Filter I} {F : Filter J} {f : J → I}
    {A : I → Card} {G : J → Card} {b : ℝ}
    (hf : Tendsto f F L) (ha : Target L A b) (g : ∀ j, Like (G j) r (A (f j))) :
    Target F G (r*b) where
  v x := by simpa [(g _).v] using (((ha.v x).comp hf).const_mul r)
  w x := by simpa [(g _).w] using (((ha.w x).comp hf).const_mul r)
  e x y := by simpa [(g _).e] using (((ha.e x y).comp hf).const_mul r)
  dt := by simpa [(g _).dt] using ((ha.dt.comp hf).const_mul r)
  cross x y := by simpa [(g _).cross, mul_assoc] using (((ha.cross x y).comp hf).const_mul r)

lemma result_lap (h : OpenBank B) {I : Type} {L : Filter I} [L.NeBot] {A : I → Card} {b : ℝ}
    (ha : Target L A b) (hr : 0 ≤ r) (hM : 0 < M)
    (hw : ∀ᶠ i in L, ∃ C, Lap B (A i) M 1 C) : Result B (r*b) := by
  let S := {i // ∃ C, Lap B (A i) M 1 C}
  let J := S × ℕ
  let L₀ : Filter S := comap Subtype.val L
  let F : Filter J := L₀ ×ˢ atTop
  have : L₀.NeBot := comap_neBot_iff.mpr fun t ht => by
    obtain ⟨i, hi, hit⟩ := (hw.and (eventually_mem_set.mpr ht)).exists
    exact ⟨⟨i, hi⟩, hit⟩
  have hf : Tendsto (fun j => j.1.val) F L := tendsto_comap.comp tendsto_fst
  have mesh0 : Tendsto (fun j => mesh j.2) F (𝓝 0) := by
    have lim : Tendsto mesh atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact lim.comp tendsto_snd
  choose X hx using (fun j : J => j.1.property)
  choose Y hy like fourth lab using (fun j => mint h hr hM (hx j) j.2)
  choose m hm using lab

  exact ⟨J, F, inferInstance, Y, m, target_like hf ha like, hy, max _ _,
    fun j k => le_max_of_le_left (fourth j k),
    fun j z => ⟨(hm j z).1, le_max_of_le_right (hm j z).2.1⟩,
    fun _ hε => (mesh0.eventually_lt_const hε).mono fun j hj z =>
      (hm j z).2.2.trans_lt hj⟩

theorem result (h : OpenBank B) (s : Start B) (a : ℝ) (ha : 0 < a) : Result B a := by
  obtain ⟨I, L, hL, A, F, b, hb, ht, hp, M, he⟩ := s
  have hm : 0 < max M 1 := lt_max_of_lt_right zero_lt_one
  rw [← div_mul_cancel₀ a hb.ne']
  refine result_lap h ht (by positivity) hm ?_
  filter_upwards [he] with i hi
  obtain ⟨hf, X, hX, hA, hF⟩ := hp i
  refine run h hm ⟨fun j => le_max_of_le_left (hi j).1, fun j => le_max_of_le_left (hi j).2.1⟩
    ⟨fun j => le_max_of_le_left (hi j).2.2, fun j => ?_⟩ hf hX hA hF
  simp [Card.tpow, hf.t, avg_const (h.legal _ hX _ hF)]

end Yield
