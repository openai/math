module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Teeth

/-!
# Knots (supersingular points)

They are fixed by the spin and incident with *all* sails. And they
persist in the page tower.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

open Auto.GL2

lemma upper_helm (z : ℤ_[q]) :
    (helm (Reel.upper z)).ga = hereG q (upper z) := by
  rw [helm_ga, ← hereG_kin]
  exact congrArg _ (kin_upper ..)

variable [FiberAPI]

lemma upper_small (z : ℤ_[q]) {f} (h : glow q f ≤ 1) :
    glow q (helm (Reel.upper z) • f - f) < 1 := by
  rw [glow_eq] at *
  exact residue_upper (reduces q) (upper_helm z) rfl h

lemma upper_same (z : ℤ_[q]) (f) :
    glow q (helm (Reel.upper z) • f) = glow q f := by
  rw [glow_eq]
  exact gauss_upper (reduces q).nonarch (upper_helm z) rfl f

namespace Page.Point

variable {A : Page q} {x : A.Point}

/-- Inertia at a line puts the point stabilizer over a large subgroup. -/
lemma Clear.post (c : x.Clear) {h : Reel q} (i : x.On (whirl h))
    {a : Reel q} (z : ℤ_[q])
    (e : Kq.res q A.n a.1 = Kq.res q A.n (h.1 * upper z * h.1⁻¹)) :
    Sends (helm a) x.R x.R := by
  refine c.by_power (helm_harbor a) (A.staysF _ (helm_mem a)) le_rfl i
    one_ne_zero (k := 1) ?_
  intro f hf
  have le := x.cuts.bound i hf
  rw [whirl_w] at le ⊢
  rw [pow_one,pow_one,smul_sub,
    A.helm_agree (h := h * Reel.upper z * h⁻¹) e (x.le hf),
    mul_assoc,map_mul,map_mul,mul_smul,map_inv,inv_smul_smul,mul_smul]
  exact upper_small z (by rwa [map_inv] at le)

lemma Knot.post (k : x.Knot) (g : Reel q) (t : ℤ_[q]) :
    Sends (helm (g * Reel.upper t * g⁻¹)) x.R x.R := by
  obtain ⟨h,i,j⟩ := k.seen g.1
  obtain ⟨z,e⟩ := exists_upper_conj (Reel.det (g⁻¹*h)) (line_eq.mp j) t
  refine k.clear.post i z ?_
  change Kq.res q A.n (g.1 * upper t * g.1⁻¹) = _
  change Kq.res q A.n (upper t * (g.1⁻¹ * h.1)) =
    Kq.res q A.n (g.1⁻¹ * h.1 * upper z) at e
  rw [← mul_right_inj (a := Kq.res q A.n g.1⁻¹),
    ← mul_left_inj (a := Kq.res q A.n h.1)]
  simpa only [← map_mul, mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using e

lemma Knot.spin (k : x.Knot) (g : Reel q) :
    Sends (helm g) x.R x.R := by
  induction g using Reel.induct with
  | u a => simpa using k.post 1 a
  | l a =>
    have e : Reel.lower a = Reel.turn * Reel.upper (-a) * Reel.turn⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]
      exact Subtype.ext (by change lower a * turn = turn * upper (-a); rw [turn_mul_upper,neg_neg])
    rw [e]; exact k.post ..
  | mul b c => rw [map_mul]; exact b.mul c

lemma Knot.on (k : x.Knot) (s : Sail q) : x.On s := by
  obtain ⟨g,l⟩ := A.whirling s
  apply (on_like l).mpr
  obtain ⟨h,i⟩ := x.exists_whirl
  simpa only [inv_mul_cancel_right] using on_rotate (k.spin (g*h⁻¹)) i

lemma Knot.fixed {y : A.Point} (k : x.Knot)
    {g : Reel q} (s : Sends (helm g) x.R y.R) : y = x :=
  (Deck.inverse (helm_mem g) s).unique (Deck.inverse (helm_mem g) (k.spin g))

omit [FiberAPI] in
lemma e₂_out (p : A.n ≠ 0) : e₂ ∉ line A.n (1 : Kq q) := by
  have : Fact (1 < q.val ^ A.n) := ⟨one_lt_pow₀ q.2.one_lt p⟩
  simp [line_one,e₂]

variable {E : Page q} {y : E.Point}

lemma Clear.le (h : A ≤ E) (le : x.R ≤ y.R) : x.Clear ↔ y.Clear :=
  Clear.motion (a := 1) (fun _ m => by rw [one_smul]; exact le m)
    (one_mem _) (fun _ m => by rw [one_smul]; exact Page.mono h m)

-- We use vanishing at any lower level to obstruct slimness.
lemma Knot.up_std (k : x.Knot) (h : A ≤ E) (le : x.m ≤ y.m)
    (c : y.Clear) (i : y.On (mast q)) : y.Knot := by
  have p := mono_n h
  by_contra n
  have slim := c.slim (by have := k.pos; omega) n i
  have m := le (k.all e₂)
  have nz : A.peg e₂ ≠ 0 := by mist only [A.peg_one (g := 1) (e₂_out k.pos)]
  have b := y.le (y.ring.pocket.le m)
  obtain ⟨_,hw,l⟩ := y.small m
  have one := all_beams (fun w => w (A.peg e₂) = 1)
    (fun _ _ e => by rw [e b]; exact id)
    (fun r t => A.peg_place nz r (c r t))
    (fun g j => A.peg_one (by
      have u := (mem_flag ..).mpr (line_eq_one.mp (slim.on j))
      rw [line_eq_one.mpr ((mem_flag ..).mp (flag_anti q p u))]
      exact e₂_out k.pos))
    hw
  exact l.ne one

lemma Knot.up {r} (k : (A.land r).Knot) (h : A ≤ E) :
    (E.land r).Knot := by
  have c := (Clear.le h (mono_land h r)).mp k.clear
  obtain ⟨g,y,s,i⟩ := (E.land r).rotate
  have d := helm_mem g
  have u := Deck.inverse d s
  have b := (Clear.motion s (helm_harbor g) (E.staysF _ d)).mpr c
  have l : (A.land r).m ≤ y.m := by
    intro f hf
    simpa using u.m (inv_mem (helm_harbor g))
      (mono_m h r ((k.spin g).m (helm_harbor g) hf))
  have z := k.up_std h l b i
  rwa [z.fixed s]

lemma Clear.knot_of_all (c : x.Clear) (p : A.n ≠ 0)
    (on : ∀ s, x.On s) : x.Knot := by
  by_contra n
  have h := c.slim p n (on _)
  have j := h.on (on (whirl Reel.turn))
  have t : act Reel.turn.1 e₁ ∈ line A.n (1 : Kq q) := line_eq_iff.mp j
  exact e₂_out p (by simpa [Reel.turn,act_e₁,e₂] using t)

lemma Knot.back {r} (k : (E.land r).Knot) (h : A ≤ E) (p : A.n ≠ 0) :
    (A.land r).Knot :=
  ((Clear.le h (mono_land h r)).mpr k.clear).knot_of_all p fun _ =>
    ⟨Sail.cut _,(mono_land h r).trans (k.on _).2⟩

end Page.Point

namespace Seat

/-- Stable supersingular condition on a seat. -/
def OverKnot (r : Seat q) : Prop := ∃ A : Page q, (A.land r).Knot

variable {r : Seat q}

lemma OverKnot.knot (k : r.OverKnot) {A : Page q} (p : A.n ≠ 0) :
    (A.land r).Knot :=
  let ⟨B,k⟩ := k
  let ⟨_,h,u⟩ := exists_ge_ge A B
  (k.up u).back h p

lemma OverKnot.all (k : r.OverKnot) (A : Page q) :
    (A.land r).Clear ∧ ∀ s, (A.land r).On s :=
  let ⟨B,k⟩ := k
  let ⟨_,h,u⟩ := exists_ge_ge A B
  have le := Page.mono_land h r
  have t := k.up u
  ⟨(Page.Point.Clear.le h le).mpr t.clear,fun _ => ⟨Sail.cut _,le.trans (t.on _).2⟩⟩

end Seat
end OAI.NumberTheory.RankCircuits.XL.Fiber
