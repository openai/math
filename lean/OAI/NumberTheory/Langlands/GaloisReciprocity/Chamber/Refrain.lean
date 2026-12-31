module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Station
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.BathOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Upright
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps

/-!
# Synthesizing a kick

Repeat row or column kicks on a stage. Unit gauge symmetries
of the fresh-marker seed let us vary the coefficient of each.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch

namespace Repeat

variable {S : Static} {A Y B : Alphabet}
variable {ι : Type} [Fintype ι]
variable {X : Stage S ι A} (h : X.Sound)
variable (p : Port Y A) (d : S.Flag B)
variable (k l : ι → (A.prod B).Gate (A.prod B))

include h

private lemma motion_refl (r : ∀ i, k i = .refl _) : X.motion d k = 0 := by
  rw [funext r, Stage.motion, h.act_refl, dist_self]

private lemma motion_trans :
    X.motion d (fun i => (k i).trans (l i)) ≤ X.motion d k + X.motion d l := by
  unfold Stage.motion
  rw [h.act_trans]
  refine (dist_triangle _ (X.act l (X.base d)) _).trans ?_
  rw [h.dist_act, add_comm]

private abbrev lift (u : B.Gate B) := (Lab.Gate.refl A).prod u

private lemma motion_le
    (u : B.Gate B) (hu : S.run u.port d = d)
    (e : ∀ i, (k i).trans (lift u) = (lift u).trans (l i)) :
    X.motion d l ≤ X.motion d k := by
  have f : X.act (fun _ => lift u) (X.base d) = X.base d := by
    rw [h.act_const, lift, Stage.base]
    change X.run ((Port.refl A).prod u.port) _ = _
    rw [Screen.run_prod_adjoin, Rack.run_refl, hu]
  unfold Stage.motion
  calc
    _ = dist (X.act (fun _ => lift u) (X.base d))
        (X.act l (X.act (fun _ => lift u) (X.base d))) := by rw [f]
    _ ≤ _ := by
      rw [← h.act_trans, ← funext e, h.act_trans, h.dist_act]

private lemma motion_sum {J : Type*} [Fintype J] {M : Type*} [AddCommMonoid M]
    (a : M → ι → (A.prod B).Gate (A.prod B))
    (zero : ∀ i, a 0 i = .refl _)
    (add : ∀ x y i, a (x+y) i = (a x i).trans (a y i))
    (r : J → M) (cost : J → ℝ)
    (le : ∀ j, X.motion d (a (r j)) ≤ cost j) :
    X.motion d (a (∑ j, r j)) ≤ ∑ j, cost j := by
  classical
  induction Finset.univ (α := J) using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, motion_refl h _ _ zero]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, funext (add _ _)]
    exact (motion_trans h ..).trans (add_le_add (le j) ih)

variable [CommRing B]

def rotate (u : Bˣ) : B.Gate B :=
  ⟨{ toFun := fun z => (u : B) * z
     invFun := fun z => (↑u⁻¹ : B) * z
     left_inv := fun _ => by simp
     right_inv := fun _ => by simp }, trivial⟩

variable (g : ∀ u : Bˣ, S.run (rotate u).port d = d)

variable {J : Type*} [Fintype J] (x : J → B)
variable (hx : ∀ j, x j = 0 ∨ IsUnit (x j))

include g hx

set_option backward.isDefEq.respectTransparency.types false in
lemma row (r : J → ι → Y → B) :
    X.motion d (fun i => pluck p (fun y => ∑ j, x j * r j i y)) ≤
      ∑ j, X.motion d (fun i => pluck p (r j i)) := by
  let a (f : ι → Y → B) (i : ι) := pluck p (f i)
  have zero : ∀ i, a 0 i = .refl _ := by
    intro i
    ext z
    simp [a, pluck_apply]
  let c (j : J) (i : ι) (y : Y) := x j * r j i y
  have e : (fun i y => ∑ j, x j * r j i y) = ∑ j, c j := by funext; simp [c]
  conv_lhs => arg 3; change a _; rw [e]
  refine motion_sum h _ _ zero ?_ _ _ ?_
  · intro f g i
    ext z
    simp [a, pluck_apply, sub_add_eq_sub_sub]
  intro j
  rcases hx j with hj | hj
  · have z : c j = 0 := by funext; simp [c, hj]
    rw [z, motion_refl h _ _ zero]
    exact dist_nonneg
  · obtain ⟨u,hu⟩ := hj
    apply motion_le h _ _ _ _ (g u)
    intro i
    ext z
    simp [a, c, pluck_apply, lift, rotate, ← hu, mul_sub]

variable [AddCommGroup Y]

lemma col (r : J → ι → B → Y) (q : ι → B → Y) {t : ℝ}
    (few : ∀ i, Few t (fun z => q i z - ∑ j, r j i (x j * z))) :
    ∃ f : ι → B → Y,
      X.motion d (fun i => tap p (f i)) ≤ ∑ j, X.motion d (fun i => tap p (r j i))
      ∧ ∀ i, Few t (fun z => q i z - f i z) := by
  classical
  let a (f : ι → B → Y) (i : ι) := tap p (f i)
  have zero : ∀ i, a 0 i = .refl _ := by
    intro i
    ext z
    simp [a, tap_apply]
  let c (j : J) (i : ι) (z : B) := if IsUnit (x j) then r j i (x j * z) else 0
  refine ⟨∑ j, c j, motion_sum h _ _ zero ?_ _ _ ?_, ?_⟩
  · intro f g i
    ext z
    simp [a, tap_apply, sub_add_eq_sub_sub]
  · intro j
    by_cases hj : IsUnit (x j)
    · obtain ⟨u,hu⟩ := hj
      apply motion_le h _ _ _ _ (g u⁻¹)
      intro i
      ext z
      simp [a, c, tap_apply, lift, rotate, ← hu]
    · have z : c j = 0 := by funext; simp [c,hj]
      rw [z, motion_refl h _ _ zero]
      exact dist_nonneg
  · intro i
    obtain ⟨C,cf,m,mb,hm⟩ := few i
    refine ⟨C,cf,m,mb,fun z w e => ?_⟩
    specialize hm z w e

    rw [sub_eq_sub_iff_sub_eq_sub] at hm ⊢
    simp only [Finset.sum_apply, hm, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rcases hx j with h0 | h0
    · simp [c, h0]
    · simp [c, h0]

end Repeat
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

/-! Forum estimate via mimics. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch _root_.Filter
variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E} {s : Scale} {P : Season m}

private lemma rotate {S} (T : Thermal S) {R : Type} [CommRing R] [Finite R]
    (g : DigitPack R) (u : g.Sˣ) :
    S.run (Repeat.rotate (B := g.Solo) u).port (T.bathSolo g) = T.bathSolo g := by
  apply T.gate_lag
  intro i x y
  change g.strip.Agree i ((↑u⁻¹ : g.S)*x) ((↑u⁻¹ : g.S)*y) ↔ _
  have f (a z w : g.S) (h : g.strip.Agree i z w) : g.strip.Agree i (a*z) (a*w) := by
    simpa [dotProduct] using g.agree_dot (ι := Unit)
      (fun _ => z) (fun _ => w) (fun _ => a) (fun _ => h)
  exact ⟨fun h => by simpa using f ↑u _ _ h, f _ _ _⟩

namespace Station

open Player

variable (r : Station m s) (q : Side)

def tolls (u : Forum r.g) {n} (j : Beats n) :=
  (u.stage r.a.y).motion r.d (r.strike q ∘ u.addr (tick j))

private def exponent : Side → ℕ | .low => 47 | .high => 2

namespace Valid

variable {r q}
variable (v : r.Valid P)
include v

open Tambour.Good

private lemma pluck_fix (f : m.foyer s → (m.pack s).Solo) :
    r.g.S.run (pluck r.p f).port (blank r.a.v) = blank r.a.v := by
  have h : Backdrop r.p r.a.v := v.muted.backdrop
  unfold pluck blank
  exact (h.idle (m.pack s).Solo).fixed (shove f)

private lemma tap_fix (f : (m.pack s).Solo → m.foyer s) :
    r.g.S.run (tap r.p f).port (blank r.a.v) = blank r.a.v := by
  have h : Backdrop r.p r.a.v := v.muted.backdrop
  unfold tap blank
  exact (h.idle (m.pack s).Solo).fixed (stroke f)

private lemma fixes (i) :
    r.g.S.run (r.strike q i).port (blank r.a.v) = blank r.a.v := by
  cases q
  · exact v.pluck_fix (r.f.row i)
  · exact v.tap_fix (r.f.col i)

variable {u : Forum r.g} {b}
variable (mid : s.Mid b) (hu : u.Valid s q b) (hp : u.p ∈ P.S)
include mid hu hp

private lemma mimic :
    ∃ k, (u.stage r.a.y).motion r.d k ≤ ∑ j : Beats P.n, r.tolls q u j ∧
      (∀ i, r.g.S.run (k i).port (blank r.a.v) = blank r.a.v) ∧
      (∀ i, (r.drum q).Opp (k i)) ∧
      ∀ i, dist ((r.drum q).sparkle (r.strike q (u.addr 0 i)))
        ((r.drum q).sparkle (k i)) ≤ 1/s.M^(exponent q) := by
  have sx : (u.stage r.a.y).Sound := hu.sound
  cases q
  · obtain ⟨x,hx,few⟩ := v.play.recall.row mid u hu hp
    let f (i) (y : m.foyer s) := ∑ j, x j * r.f.row (u.addr (tick j) i) y
    refine ⟨fun i => pluck r.p (f i), Repeat.row sx r.p r.d (rotate r.T (m.pack s)) x hx
      (fun j i => r.f.row (u.addr (tick j) i)), ?_, ?_, ?_⟩
    · exact fun i => v.pluck_fix (f i)
    · exact fun i => r.T.drum_pluck r.d r.p (f i)
    · intro i
      exact v.noise (k := 4) (by decide)
        (v.bound.pluck r.d r.p (r.f.row (u.addr 0 i)) (f i) (few i))
  · obtain ⟨x,hx,few⟩ := v.play.recall.col mid u hu hp
    obtain ⟨f,pay,hf⟩ := Repeat.col sx r.p r.d (rotate r.T (m.pack s)) x hx
      (fun j i => r.f.col (u.addr (tick j) i)) (fun i => r.f.col (u.addr 0 i)) few
    refine ⟨fun i => tap r.p (f i), pay, fun i => v.tap_fix (f i),
      fun i => r.T.drum_tap r.d r.p (f i), ?_⟩
    intro i
    exact v.noise (k := 94) (by decide)
      (v.bound.tap r.d r.p (r.f.col (u.addr 0 i)) (f i) (hf i))

omit mid hp in
private lemma stipend :
    dist (u.stage r.a.y).point (u.scene.play r.a.v) + dist r.d 0 ≤ s.M^102 := by
  have e : dist (u.stage r.a.y).point (u.scene.play r.a.v) ≤ s.M^101 := by
    rw [← u.beam.flag_play]
    exact (Beam.Upright.dist_le ⟨hu.rk_beam⟩ _ _).trans v.muted.dist
  have e' : dist r.d 0 ≤ s.M^101 := by
    obtain ⟨a,ha,h⟩ := v.organ.hum
    have hx := h.dist_sq
    apply le_of_sq_le_sq _ (pow_nonneg (zero_le_one.trans v.mp) _)
    exact hx.le.trans (ha.trans (by rw [← pow_mul]; exact pow_le_pow_right₀ v.mp (by decide)))
  refine (add_le_add e e').trans ?_
  rw [← two_mul, pow_succ' s.M 101]
  exact mul_le_mul_of_nonneg_right (by linarith [v.big]) (pow_nonneg (zero_le_one.trans v.mp) _)

theorem refrain (quiet : ∀ j : Beats P.n, r.tolls q u j ≤ 2/s.M) :
    (q = .low →
      (r.drum q).bill (u.stage r.a.y) (r.strike q ∘ u.addr 0) ≤ s.M^56) ∧
    (r.drum q).dim (u.stage r.a.y) (r.strike q ∘ u.addr 0) ≤ (4*P.n+1)/s.M := by
  have m0 : 0 < s.M := lt_of_lt_of_le zero_lt_one v.mp
  obtain ⟨k,cost,f,o,d⟩ := v.mimic mid hu hp
  have pay : (u.stage r.a.y).motion r.d k ≤ 4*P.n/s.M := by
    apply (cost.trans (Finset.sum_le_sum fun j _ => quiet j)).trans
    simp [Beats]
    apply le_of_eq; ring
  obtain ⟨bl,dl⟩ := (v.drum q).compare (X := u.stage r.a.y)
    (k := r.strike q ∘ u.addr 0) hu.sound hu.rank (fun i => v.fixes _) f o pay
    (by positivity : 0 ≤ 1/s.M^exponent q) d
  refine ⟨?_, dl.trans ?_⟩
  · rintro rfl
    refine bl.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right (v.stipend hu)
      (by positivity))).trans ?_)
    rw [exponent, mul_one_div, show s.M^102 = s.M^55 * s.M^47 from pow_add _ 55 47,
      mul_div_cancel_right₀ _ (pow_pos m0 _).ne', pow_succ' _ 55]
    have ns : (P.n:ℝ) ≤ s.M := by
      unfold Scale.M
      exact_mod_cast Nat.le_trans (Nat.le_add_right _ _) v.span
    have cap : 4*(P.n:ℝ)/s.M ≤ 4 := by rw [div_le_iff₀ m0]; gcongr
    have h := one_le_pow₀ (n := 55) v.mp
    linarith only [cap, h,
      mul_le_mul_of_nonneg_right v.big (zero_le_one.trans h)]
  · rw [add_div]
    gcongr
    exact le_self_pow₀ v.mp (by cases q <;> decide)

end Valid
end Station
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
