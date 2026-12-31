module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Signals
public import OAI.NumberTheory.Langlands.ConeDefs
import OAI.NumberTheory.Langlands.CAT0ParallelSet

/-!
# The cone endgames of the Hodge clashes

It remains to check specific identities of signed readings by
matrix arithmetic; these are collected as `Board.Counters`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
open _root_.Filter Topology

section Trip
variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X]

/-- A trip carrying a direction x to y. -/
structure Arrow (u v x y : X) : Prop where
  par : ConeParallel u v y
  eq : coneAdd x u = coneAdd y u
  radius : dist x 0 = dist y 0

def trip (u v : X) (n : ℝ) (z : X) :=
  coneAdd (coneAdd z (dilate n u)) (dilate n v)

variable {u v x y : X}

omit [CAT0Cone X] in
lemma Arrow.refl (h : ConeParallel u v x) : Arrow u v x x := ⟨h, rfl, rfl⟩

private lemma cost (n) (z w : X) :
    dist (trip u v n z) (trip u v n w) ≤ dist z w := by
  have cost' (a b c : X) : dist (coneAdd a c) (coneAdd b c) ≤ dist a b := by
    simpa only [dist_self, add_zero] using dist_coneAdd_le a c b c
  exact (cost' ..).trans (cost' ..)

lemma trip_norm (h : ConeOpposite u v) (n) (z : X) :
    dist (trip u v n z) 0 ≤ dist z 0 := by
  have hz : trip u v n 0 = 0 := by rw [trip, coneAdd_zero_left, (h.smul n).add_eq]
  simpa only [hz] using cost (u := u) (v := v) n z 0

lemma Arrow.trip_pair (h : Arrow u v x y)
    {n η : ℝ} (hn : 0 < n) (z : X) (hz : dist z 0 ^ 2 ≤ 2 * n * η) :
    pairing z x - η ≤ pairing (trip u v n z) y := by
  have send : trip u v n (dilate n x) = dilate n y := by
    rw [trip, ← dilate_coneAdd _ _ hn.le, h.eq, ← dilate_coneAdd _ _ hn.le, h.par.cancel]
  have d := pow_le_pow_left₀ dist_nonneg (cost (u := u) (v := v) n z (dilate n x)) 2
  rw [send, dist_sq_eq, dist_sq_eq z, pairing_dilate_right _ _ hn.le,
    pairing_dilate_right _ _ hn.le, dist_dilate_zero _ hn.le,
    dist_dilate_zero _ hn.le, h.radius] at d
  apply le_of_mul_le_mul_left _ hn
  linarith only [d, hz, sq_nonneg (dist (trip u v n z) 0)]

end Trip

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]
  {r : Rules p A} {B : Blocks p} {t : Run} {J : ℕ} {ρ : Reel}

namespace Board
variable (D : Board A B t J ρ)

/-- Graph cancellation sum. -/
def remainder {Z} [Fintype Z] (z : Z ↪ B.Ax J) (l) (g : D.Diagram Z) (d : t.Bits) :=
  coneAdd (coneAdd (coneAdd
    ((D.read l).pos (g.graph d z)) (D.staticRay l (.lift d)))
    (D.staticRay l .negPad)) (D.staticRay l .negY)

/-- One experiment-coordinate prefix. -/
def cell (l) (d : t.Bits) (a : Fin J) :=
  (D.read l).pos (Matrix.single (B.iz J a) (B.iz J a) (D.pref d))

structure Counters : Prop where
  trip (Θ : ℕ → Matrix B.X (Fin J) A) :
    ∃ u v, ConeOpposite u v ∧
      (∀ l a, ConeParallel u v (D.staticRay l a)) ∧
      ∀ l Q R, Arrow u v (D.cap l (B.ix J) Q R)
        (D.cap l (B.iz J) Q (fun n m => R n m * Θ n))
  w (d : t.Bits) (hd : ∀ᶠ n in t.u.f, d.count n ≤ (t.s n).kx)
      (l) (g : D.Diagram B.X) :
    let f := D.remainder (B.ix J) l g d
    pairing (D.staticRay l .suffix) f ≤ 0 ∧ 0 ≤ pairing (D.nX l) f
  e (d : t.Bits) (a : Fin J) (l l') (g : D.Diagram (Fin J)) :
    IsUnit (g.defect a ()) → (∀ b, b ≠ a → g.defect b () = 0) →
    D.remainder (B.iz J) l g d = D.cell l' d a
  pack (d : t.Bits) (l : ρ.L) :
    ∃ y : D.S, dist y 0 ^ 2 = Static.value (t := t) B .suffix + J * d.val ∧
      ∀ x, pairing x (D.staticRay l .suffix) + ∑ a, pairing x (D.cell l d a) ≤ pairing x y

end Board

namespace Archive
open Board
variable {i : Fin B.r} {s : Archive r B t i J} {η : ℝ}

lemma Trial.pair_remainder {Z} [Fintype Z] {z : Z ↪ B.Ax J} {Θ : ℕ → Matrix B.X Z A}
    {x : s.D.S} (hx : s.Trial z Θ η x)
    {l} {g : s.E.Diagram Z} {d}
    (hg : target B t - η ≤ pairing (s.grade x) ((s.E.read l).pos (g.graph d z))) :
    d.val - 4 * η ≤ pairing (s.grade x) (s.E.remainder z l g d) := by
  have step {u} {r : ℝ} (hu : r ≤ pairing (s.grade x) u) (a) :
      r + (Static.value B a - η) ≤ pairing (s.grade x) (coneAdd u (s.E.staticRay l a)) := by
    refine (add_le_add hu (hx.grade_static l a)).trans ?_
    rw [pairing_comm _ u, pairing_comm (s.grade x), pairing_comm (s.grade x)]
    exact pairing_coneAdd_ge ..
  refine le_trans ?_ (step (step (step hg (.lift d)) .negPad) .negY)
  simp only [target, Static.value]
  linarith

theorem wBound (s : Archive r B t i 0) (k : s.E.Counters) : s.WBound := by
  intro hw d hd ε hε test
  obtain ⟨l, g, pair⟩ := s.signalW d hε test
  obtain ⟨suf, nX⟩ := k.w d hd l g
  have lo := s.trial.pair_remainder pair
  have k := pairing_coneAdd_ge (s.grade s.x) (s.E.nX l) (s.E.remainder (B.ix 0) l g d)
  rw [s.cancel hw] at k
  linarith only [k, suf, nX, lo]

lemma exists_trial (k : s.D.Counters) (Θ : ℕ → Matrix B.X (Fin J) A) (hη : 0 < η) :
    ∃ x : s.D.S, s.Trial (B.iz J) Θ η x := by
  obtain ⟨u, v, opp, par, arrow⟩ := k.trip Θ
  let n := dist s.x 0 ^ 2 / (2 * η) + 1
  have pn : 0 < n := by unfold n; positivity
  have hn : dist s.x 0 ^ 2 ≤ 2 * n * η := by
    rw [mul_right_comm, mul_comm _ n, ← div_le_iff₀ (by positivity)]
    exact le_add_of_nonneg_right zero_le_one
  refine ⟨trip u v n s.x, ?_, (pow_le_pow_left₀ dist_nonneg (trip_norm opp ..) _).trans
    s.budget, fun l a => ?_, fun l Q => ?_⟩
  · intro a
    simp [Blocks.iz, Blocks.iu, Blocks.iy]
  · exact (sub_le_sub (s.initial l a) le_rfl).trans
      ((Arrow.refl (par l a)).trip_pair pn _ hn)
  · exact (sub_le_sub (s.start l Q) le_rfl).trans ((arrow ..).trip_pair pn _ hn)

theorem eBound (s : Archive r B t i J) (k : s.D.Counters) (k' : s.E.Counters) :
    s.EBound := by
  intro Θ d ε hε test
  apply le_of_forall_pos_le_add
  intro δ hδ
  let η := δ / (2 + 8 * J)
  obtain ⟨x, hx⟩ := exists_trial k Θ (by unfold η; positivity : 0 < η)
  obtain ⟨l⟩ := s.reel.existsLayout
  obtain ⟨y, cost, hy⟩ := k'.pack d l
  have lo : Static.value (t := t) B .suffix - η + J * (d.val - 4 * η) ≤ pairing (s.grade x) y := by
    refine le_trans (add_le_add (hx.grade_static ..) ?_) (hy _)
    have card : ∑ _a : Fin J, (d.val - 4 * η) = J * (d.val - 4 * η) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← card]
    refine Finset.sum_le_sum (fun a _ => ?_)
    obtain ⟨l', g, pair, u, zero⟩ := hx.signalE d a hε (test a)
    rw [← k'.e d a l' l g u zero]
    exact hx.pair_remainder pair
  have hη : η * (2 + 8 * J) = δ := div_mul_cancel₀ _ (by positivity)
  have hi := hx.grade_norm
  unfold pot at hi
  linarith only [dist_sq_eq (s.grade x) y, sq_nonneg (dist (s.grade x) y), hi, cost, lo, hη]

end Archive

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
