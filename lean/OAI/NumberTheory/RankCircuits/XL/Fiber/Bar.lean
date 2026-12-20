module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Shades

/-!
# Local equations for verticals

Equations generating radical vertical ideals: characterized at incident
vertical cuts by smallness, on a specified set. Includes tooth pegs at
minimal constants; over a larger field such pegs still cut out the same
sets but with multiplicity, so we will use other equations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

namespace Page.Point

variable [FiberAPI] {A : Page q}

structure Bar (x : A.Point) (f : X) (P : Reel q → Prop) : Prop where
  mem : f ∈ x.R
  seat : ∀ r, A.land r = x → r.w f = 1
  wall : ∀ g, x.On (whirl g) → P g → (whirl g).w f = (whirl g).w A.z
  away : ∀ g, x.On (whirl g) → ¬ P g → (whirl g).w f = 1

namespace Bar

variable {x : A.Point} {f t : X} {P Q : Reel q → Prop}
variable (h : x.Bar f P)
include h

lemma ne : f ≠ 0 := by mist only [h.seat _ x.lands]

lemma small {g} (i : x.On (whirl g)) (p : P g) :
    (whirl g).w f < 1 := by rw [h.wall g i p]; exact (whirl g).small _

lemma cuts (m : t ∈ x.R)
    (w : ∀ g, x.On (whirl g) → P g → (whirl g).w t < 1) :
    t ∈ x.R * ⌜f⌝ := by
  refine measure (x.le m) (x.le h.mem) (fun r e => ?_) (fun g i => ?_)
  · rw [h.seat _ e]
    exact x.cuts.bound (x.seat_beam.mpr e) m
  by_cases p : P g
  · rw [h.wall g i p]
    exact (A.tick _).bound (x.le m) (w g i p)
  rw [h.away g i p]
  exact x.cuts.bound i m

lemma divides : A.z ∈ x.R * ⌜f⌝ :=
  h.cuts (x.ring.pocket.le x.z) fun _ _ _ => Sail.small ..

lemma eq (k : x.Bar t Q) (e : ∀ g, P g ↔ Q g) :
    x.R * ⌜f⌝ = x.R * ⌜t⌝ := by
  silk [h.cuts k.mem (fun g i p => k.small i ((e g).mp p)),
    k.cuts h.mem (fun g i p => h.small i ((e g).mpr p)),x.ring]

lemma disjoint (m : t ∈ x.R) (d : ∀ g, x.On (whirl g) → P g → (whirl g).w t = 1) :
    (∀ w ∈ beams q x.R, w f = 1 ∨ w t = 1) := by
  intro w
  refine all_beams (fun w => w f = 1 ∨ w t = 1)
    (fun _ _ e => by rw [e (x.le m),e (x.le h.mem)]; exact id)
    (fun r e => .inl (h.seat _ e)) ?_
  intro g i
  by_cases p : P g
  · exact .inr (d g i p)
  exact .inl (h.away g i p)

lemma stiff_pair (k : x.Bar t Q) (d : ∀ g, P g → ¬ Q g) :
    Stiff x.R f t :=
  stiff x.cuts h.ne h.mem k.mem (h.disjoint k.mem (fun g i p => k.away g i (d g p)))

lemma stiff_shine (b : Shine q t) (m : t ∈ x.R) : Stiff x.R f t :=
  stiff x.cuts h.ne h.mem m (h.disjoint m fun _ _ _ => b _)

lemma stiff_against (b : Shine q t) (m : t ∈ x.R) : Stiff x.R t f :=
  stiff x.cuts b.ne m h.mem (fun _ i => (h.disjoint m (fun _ _ _ => b _) _ i).symm)

omit h in
lemma product {ι : Type*} [Fintype ι] (f : ι → X) (P : ι → Reel q → Prop)
    (bar : ∀ i, x.Bar (f i) (P i))
    (sep : ∀ g i j, P i g → P j g → i = j) :
    x.Bar (∏ i, f i) (fun g => ∃ i, P i g) where
  mem := x.ring.box.prod_mem (fun i _ => (bar i).mem)
  seat r e := by rw [map_prod,Finset.prod_eq_one (fun i _ => (bar i).seat r e)]
  wall g e p := by
    obtain ⟨i,m⟩ := p
    rw [map_prod, Fintype.prod_eq_single i, (bar i).wall g e m]
    exact fun j n => (bar j).away g e (fun k => n (sep g _ _ k m))
  away g e p := by
    rw [map_prod]
    exact Finset.prod_eq_one fun i _ => (bar i).away g e (fun k => p ⟨i,k⟩)

end Bar

lemma z_bar (x : A.Point) : x.Bar A.z (fun _ => True) where
  mem := x.ring.pocket.le x.z
  seat r _ := r.z _
  wall _ _ _ := rfl
  away _ _ n := (n trivial).elim

end Page.Point

namespace Page

/-- Distinguished tooth peg (for a column completing to a basis). -/
def rib (A : Page q) (g : Kq q) := A.peg (act g e₁)

variable [FiberAPI] {A : Page q}

lemma rib_one {g} {s : Reel q} (e : line A.n s.1 ≠ line A.n g) :
    (whirl s).w (A.rib g) = 1 :=
  A.peg_one (line_eq_iff.not.mp (Ne.symm e))

lemma rib_small {g} {s : Reel q} (e : line A.n s.1 = line A.n g) :
    (whirl s).w (A.rib g) < 1 :=
  (A.peg_small ..).mpr (line_eq_iff.mp e.symm)

/-- At minimal constants, the value corresponds to a uniformizer. -/
lemma rib_wall (m : A.Minimal) (p : A.n ≠ 0) {g} {s : Reel q}
    (e : line A.n s.1 = line A.n g) :
    (whirl s).w (A.rib g) = (whirl s).w A.z := by
  rw [rib,peg_w,← act_mul,act_e₁,dew_eq,ite_eq_left (line_eq.mp e.symm),
    ← neg_sub, AbsoluteValue.map_neg, A.z_eq, Sail.const]
  have k := frost_uniform p (char_primitive (a_unit (line_eq.mp e.symm)))
  rw [← A.minK m] at k
  exact (A.uniform.2.2.2 _ k.1 k.2.2.1).antisymm (k.2.2.2 _ A.uniform.1 A.uniform.2.2.1)

lemma rib_spin (A : Page q) (s : Reel q) (g) :
    helm s • A.rib g = A.rib (s.1*g) := by
  rw [rib,peg_spin,rib,act_mul]

namespace Point

variable {x : A.Point}

lemma Clear.rib (c : x.Clear) (g) : A.rib g ∈ x.R := c.peg _

lemma Knot.rib (k : x.Knot) (g) : A.rib g ∈ x.m := k.all _

lemma Knot.bar (k : x.Knot) (m : A.Minimal) (g) :
    x.Bar (A.rib g) (fun s => line A.n s.1 = line A.n g) where
  mem := k.clear.rib g
  seat r e := by
    obtain ⟨s,_,j⟩ := k.seen g
    have ne : A.rib g ≠ 0 := by mist only [rib_wall m k.pos j,A.nz]
    exact A.peg_place ne r (k.clear r e)
  wall _ _ := rib_wall m k.pos
  away _ _ := rib_one

lemma Knot.cover (k : x.Knot) (m : A.Minimal)
    {ι : Type*} [Fintype ι] (f : ι → Kq q)
    (sep : ∀ i j, line A.n (f i) = line A.n (f j) → i = j) :
    x.Bar (∏ i, A.rib (f i)) (fun s => ∃ i, line A.n s.1 = line A.n (f i)) :=
  Bar.product _ _ (fun _ => k.bar m _) fun _ _ _ a b => sep _ _ (a.symm.trans b)

lemma Knot.complete (k : x.Knot) (m : A.Minimal)
    {ι : Type*} [Fintype ι] (f : ι → Kq q)
    (sep : ∀ i j, line A.n (f i) = line A.n (f j) → i = j)
    (cov : ∀ g, ∃ i, line A.n g = line A.n (f i)) :
    x.R * ⌜∏ i, A.rib (f i)⌝ = x.R * ⌜A.z⌝ :=
  (k.cover m f sep).eq x.z_bar (fun _ => iff_true_intro (cov _))

end Point
end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
