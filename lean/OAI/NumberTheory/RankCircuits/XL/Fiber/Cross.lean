module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Trim

/-!
# The sharp crossing calculation

At a knot over minimal constants we prove that the two distinguished
pegs (standard columns) generate the maximal ideal.

Normalize by a needle f vanishing there. Let λ denote intersection
length (`Reach` will be enough to make this argument precise). With
Q the q-part of the level, φ the number of units mod Q, L the number
of labels, and
writing e₁,e₂ for the corresponding pegs:

* L φ Q ≥ λ(f,z), by the code `encode`.
* λ(f,z) ≥ L λ(e₁,f), by the spin and the label cover.
* λ(e₁,f) ≥ Q λ(e₁,yin), by the Qth power relation.
* λ(e₁,yin) ≥ φ λ(e₁,e₂): the key.

Indeed modulo e₁, yang=shade^Q. All three of yin, yang,
shade vanish at the knot. And shade is a base function,
so vanishing means divisibility by (z,f). It follows that
(e₁,yin-yang)=(e₁,yin).
But yin-yang vanishes on the φ labels transverse to both
standard columns, so it's divisible by their product of pegs.

Thus λ(e₁,e₂) is one, hence generation.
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

lemma Reach.repeat_all {R : Span X} {x : X} {d : ℕ}
    {ι : Type*} [Fintype ι] (f : ι → X)
    (r : Box R) (st : ∀ i, Stiff R x (f i)) (h : ∀ i, Reach R x (f i) d) :
    Reach R x (∏ i, f i) (Fintype.card ι * d) := by
  simpa using Reach.prod r Finset.univ f (fun _ => d)
    (fun i _ => st i) (fun i _ => h i)

lemma third_units {n : ℕ} (nz : n ≠ 0)
    {g : Kq q} {u : (Dig q n)ˣ} (h : line n g = line n (third u)) :
    IsUnit g.a ∧ IsUnit g.c := by
  let k := (third u)⁻¹*g
  have z : residue q n k.c = 0 := line_eq.mp h
  rw [← isUnit_residue q n nz,← isUnit_residue q n nz g.c,
    show g = third u * k from (mul_inv_cancel_left ..).symm,
    mul_a,mul_c (third u) k,map_add,map_mul,map_mul,z,third_digit,map_add,map_mul,map_mul,
    z,third_c,map_one,mul_zero,mul_zero,add_zero,add_zero,one_mul]
  exact ⟨u.isUnit.mul (a_unit z),a_unit z⟩

namespace Page

/-- Counts. -/
def sheets (A : Page q) := Fintype.card (Labels q A.n)
def width (A : Page q) := Fintype.card (Dig q A.n)ˣ

lemma sheets_pos (A : Page q) : 0 < A.sheets :=
  Fintype.card_pos_iff.mpr ⟨label A.n 1⟩
lemma width_pos (A : Page q) : 0 < A.width := Fintype.card_pos

namespace Point

variable [FiberAPI] {A : Page q} {x : A.Point} {t f : X} {d : ℕ}

lemma Clear.cap (c : x.Clear) : x.Cap (A.sheets * (A.width * q.val ^ A.n)) := by
  refine x.cap ?_ (fun a i => encode A.n (wind a q) = i)
    (fun _ _ => ⟨_,rfl⟩)
    (fun _ h _ k _ e g => A.wind_res (c.posts_le h) (c.posts_le k)
      (encode_separates (Deck.wind_det (stop_le h) _)
        (Deck.wind_det (stop_le k) _) (e.trans g.symm)))
  rw [Fintype.card_prod,Fintype.card_prod,ZMod.card]
  exact le_rfl

lemma from_base (p : Needle q t f) (mf : f ∈ x.m)
    {b} (h : b ∈ x.m) (quiet : Quiet (deck (plinth q)) b) :
    b ∈ x.R * (⌜A.z⌝ + ⌜f⌝) := by
  have l := ((perch p.param (p.chart mf)).localize (p.generates mf))
    (mem_hush.mpr ⟨h,fun _ k => quiet (stop_le k)⟩)
  silk [show hush x.posts x.R ≤ x.R from fun _ b => (mem_hush.mp b).1]

namespace Knot
variable (k : x.Knot)
include k

lemma rotate (g : Reel q) {f b} (r : Reach x.R f b d) :
    Reach x.R (helm g • f) (helm g • b) d :=
  r.slide _ (k.spin g) (Deck.inverse (helm_mem g) (k.spin g))

variable (m : A.Minimal)
include m

lemma through (g : Reel q)
    (r : Reach x.R (A.rib 1) (A.rib turn) d)
    (h : g.1.c = 0) :
    Reach x.R (A.rib 1) (A.rib (g.1*turn)) d := by
  have b := (k.bar m g.1).eq (k.bar m 1)
    (fun _ => by rw [(line_eq_one (g := g.1)).mpr (by rw [h,map_zero])])
  have t := k.rotate g r
  rw [rib_spin,rib_spin,mul_one] at t
  exact (t.swap.move (by silk [x.ring])).swap

lemma third_reach (r : Reach x.R (A.rib 1) (A.rib turn) d) :
    Reach x.R (A.rib 1) (∏ u : (Dig q A.n)ˣ, A.rib (third u)) (A.width*d) := by
  have : Nontrivial (Dig q A.n) :=
    letI : Fact (1 < q.val ^ A.n) := ⟨one_lt_pow₀ q.2.one_lt k.pos⟩
    inferInstance
  refine Reach.repeat_all _ x.ring.box (fun u => ?_) (fun u => ?_)
  · refine (k.bar m 1).stiff_pair (k.bar m _) fun g h z => ?_
    simpa [third_c] using line_eq_one.mp (z.symm.trans h)
  exact k.through m (Reel.upper _) r rfl

variable (p : Needle q t f) (mf : f ∈ x.m)
include p mf

lemma yin_factor :
    A.yin f ∈ x.m ∧ f ∈ x.R * (⌜A.rib 1⌝ + ⌜(A.yin f) ^ (q.val ^ A.n)⌝) :=
  (k.bar m 1).yin p mf (k.rib _) k.pos k.clear (fun _ _ h => h)

/-- Critical divisibility: modulo the standard line, the difference
is as good as yin itself. -/
lemma across :
    A.yin f ∈ x.R * (⌜A.rib 1⌝ + ⌜A.yin f - A.yang f⌝) := by
  have bar := k.bar m 1
  have e := k.rib 1
  have z := bar.divides
  have l := x.ring
  obtain ⟨i,r⟩ := k.yin_factor m p mf
  have j := ((k.spin Reel.turn).reflect (helm_harbor _) (p.yang_mem A k.clear)).mp
    (by rw [← yin_turn]; exact i)
  have b := p.shade_mem A k.clear
  have rel := bar.cuts
    (show A.yang f - (A.shade f) ^ (q.val ^ A.n) ∈ x.R by silk)
    (fun _ _ => p.yang_power A)
  have s := from_base p mf
    (by silk [inv_pow (A.shade f) (q.val ^ A.n)]) (p.shade_quiet A)
  -- shade in (e, yin^Q); Nakayama
  obtain ⟨d,D⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne (q.val ^ A.n))
  have pos : 0 < d := by have := one_lt_pow₀ q.2.one_lt k.pos; omega
  rw [D, pow_succ] at rel r
  refine x.ring.nak (M := x.R * ⌜A.yin f⌝) (FG.atom ..)
    (N := x.R * (⌜A.rib 1⌝ + ⌜A.yin f - A.yang f⌝)) (by silk) ?_ (by silk)
  silk

lemma factor_φ (r : Reach x.R (A.rib 1) (A.rib turn) d) :
    Reach x.R (A.rib 1) (A.yin f) (A.width * d) := by
  refine ((k.third_reach m r).move ?_).move (k.across m p mf)
  have u := (k.cover m (fun z : (Dig q A.n)ˣ => third z)
    (fun _ _ => third_distinct)).cuts
    (sub_mem (p.yin_mem A k.clear) (p.yang_mem A k.clear)) (by
      rintro g _ ⟨_,e⟩
      obtain ⟨a,b⟩ := third_units k.pos e
      exact p.across A a b)
  silk

lemma factor_q (r : Reach x.R (A.rib 1) (A.yin f) d) :
    Reach x.R (A.rib 1) f (q.val ^ A.n * d) :=
  (r.pow x.ring.box ((k.bar m 1).stiff_shine (p.yin_shine A) (p.yin_mem A k.clear)) _).move
    (k.yin_factor m p mf).2

lemma factor_sheets (r : Reach x.R (A.rib 1) f d) :
    Reach x.R A.z f (A.sheets * d) := by
  have z := (k.cover m (fun i : Labels q A.n => i.rep) (by
    intro i j e; simpa using label_eq.mpr e)).divides
  refine ((Reach.repeat_all (fun i : Labels q A.n => A.rib i.rep)
    x.ring.box
    (fun i => (k.bar m _).stiff_against p.shine (x.ring.pocket.le mf))
    (fun i => ?_)).move (by silk)).swap
  let g : Reel q := ⟨i.rep,i.det_rep⟩
  have j := k.rotate g r.swap
  rwa [p.quiet (helm_mem _),rib_spin,mul_one] at j

omit p mf in
lemma limit (r : Reach x.R (A.rib 1) (A.rib turn) d) : d ≤ 1 := by
  obtain ⟨_,_,n,h⟩ := x.pin
  have z := k.factor_sheets m n h (k.factor_q m n h (k.factor_φ m n h r))
  have w := (mul_le_mul_iff_right₀ A.sheets_pos).mp (k.clear.cap n h z)
  rw [← mul_assoc,mul_comm (q.val ^ A.n)] at w
  exact (mul_le_mul_iff_right₀ (mul_pos A.width_pos (NeZero.pos (q.val ^ A.n)))).mp
    (by simpa)

omit p mf in
theorem join (g : Reel q) :
    x.m = x.R * (⌜A.rib g.1⌝ + ⌜A.rib (g.1 * turn)⌝) :=
  Reach.sharp x.ring (k.rib _) (k.rib _) fun w => by
    have j := k.rotate g⁻¹ w
    rw [rib_spin,rib_spin,Subgroup.coe_inv,inv_mul_cancel,inv_mul_cancel_left] at j
    exact (by decide : ¬2 ≤ 1) (k.limit m j)

omit p mf in
theorem axes :
    x.m = x.R * (⌜A.peg e₁⌝ + ⌜A.peg e₂⌝) := by
  simpa [Page.rib, act_e₁,e₁,e₂,act] using k.join m 1

end Knot

/-- Regularity on a minimal page. -/
theorem regular (x : A.Point) (m : A.Minimal) :
    ∃ a b, x.m = x.R * (⌜a⌝ + ⌜b⌝) := by
  classical exact if h : x.Knot then ⟨_,_,h.axes m⟩ else ⟨_,(trim h).gen⟩

end Point
end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
