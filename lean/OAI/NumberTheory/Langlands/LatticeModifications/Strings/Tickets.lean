module

public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Tuning
public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Stair

/-!
# Rental tickets on the staircase

Strengthen Ice, Coal, Frost by allowing variable tuning, using one
choice per movement through the gear.
The original rental API is the special case of uniform tuning.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Strings

open CategoryTheory.Langlands

open Kiln Dust Supply Vacuum
open scoped Ac


namespace Tuning

def Warm (t : Tuning) (J : Finset Badges) : Prop :=
  ∀ j ∈ J, 0 < t.width j

variable {t : Tuning} {j : Badges} {J V : Finset Badges}

lemma Warm.mono (w : t.Warm J) (sub : V ⊆ J) : t.Warm V :=
  fun j hj => w j (sub hj)

lemma cost_pos_of (h : 0 < t.width j) : 0 < t.cost j :=
  div_pos h (by exact_mod_cast (t.arity j).pos)

lemma Warm.debt_nn (w : t.Warm J) : 0 ≤ t.debt J :=
  Finset.sum_nonneg fun j hj => (cost_pos_of (w j hj)).le

lemma Warm.debt_le (w : t.Warm J) (sub : V ⊆ J) : t.debt V ≤ t.debt J :=
  Finset.sum_le_sum_of_subset_of_nonneg sub fun j hj _ => (cost_pos_of (w j hj)).le

def shift (t : Tuning) (j : Badges) (k : ℕ) : ℝ := k * t.cost j

lemma shift_zero : t.shift j 0 = 0 := by simp [shift]

lemma shifts (h : 0 < t.width j) {k : ℕ} (le : k ≤ (t.arity j : ℕ)) :
    0 ≤ t.shift j k ∧ t.shift j k ≤ t.width j := by
  have p := cost_pos_of h
  refine ⟨mul_nonneg (by positivity) p.le,
    (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr le) p.le).trans ?_⟩
  have pos : (0 : ℝ) < ((t.arity j : ℕ) : ℝ) := by exact_mod_cast (t.arity j).pos
  exact (mul_div_cancel₀ _ pos.ne').le

def radius (t : Tuning) (B : ℝ) (j : Badges) (V : Finset Badges) (k : ℕ) :=
  B - t.debt (V.erase j) + t.shift j k

lemma separates (pos : 0 < t.width j) (hj : j ∈ V) {m k : ℕ} (lt : m < k) (B : ℝ) :
    t.radius B j V m ≤ B - t.debt V + t.shift j k := by
  have h : (m : ℝ) + 1 ≤ k := by exact_mod_cast lt
  unfold radius debt shift
  linarith only [Finset.add_sum_erase V t.cost hj,
    mul_le_mul_of_nonneg_right h (cost_pos_of pos).le]

end Tuning

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C) {X Y Z : N}

/-- Tickets to strike the required positions. -/
def Tickets (s : Stair G Badges X) (b : Shutter G Badges Z)
    (J : Finset Badges) (j : Badges) (r : ℕ+) (f : Mor (X ⊗ₒ Y) Z) (e : ℝ) : Prop :=
  ∀ k ≤ (r : ℕ), ∃ v : Spigot Y, G.rank v.carrier = 1 ∧
    Strike s b J j k (Palet.plug v.val f) e

def Stair.level {G : Gadget N C} (s : Stair G Badges X) (U : Finset Badges) : Band G X :=
  ⟨s.base, s.stripe U, s.lower U⟩

def Stair.Fair {G : Gadget N C} (s : Stair G Badges X) (t : Tuning) : Prop :=
  ∀ U V, t.debt U = t.debt V → s.stripe U = s.stripe V

variable (p : Book N Badge) (P : Curve) (c : Cell Badge)

def Rime (a : ℝ) (t : Tuning) (u h δ : ℝ) (H : G.c.Cut (p.v c.A)) : Prop :=
  ∃ s l : ℝ, 0 ≤ s ∧ 0 < l ∧ s + l ≤ δ*h ∧
    ∃ r : Stair G Badges (p.v c.A), r.Fair t ∧
      l*u*(P a - δ) ≤ r.span ∧
      l*u*(P a - P (a - t.debt c.G) - δ) ≤
        (r.level c.G).spanUnder H ∧
      ∀ j ∈ c.G, ∃ z : Shutter G Badges (p.v (c.A ∪ j)), z.toScreen.Roll s l ∧
        Tickets G r z c.G j (t.arity j) (p.mul c.A j (c.A ∪ j)) (δ*(l*u))

/-- Corners for the stacked differential price.
`y` is the extra grain; `c` is the whole cell including it. -/
def Lava (y : Badges) (a : ℝ) (t : Tuning) (u δ : ℝ) : Prop :=
  let J := c.G.erase y
  let B := c.A ∪ y
  ∃ s l : ℝ, 0 ≤ s ∧ 0 < l ∧ s + l ≤ δ*G.W ∧
    ∃ (r : Stair G Badges (p.v B)) (x : Spigot (p.v y)), r.Fair t ∧
      l*u*(P (a+t.width y) - P a - δ) ≤ r.span ∧
      l*u*(P (a+t.width y) - P a - P (a+t.width y - t.debt J) + P (a - t.debt J) - δ) ≤
        (r.level J).span ∧
      G.rank x.carrier = 1 ∧ ∀ j ∈ J,
        ∃ (z : Shutter G Badges (p.v (B ∪ j))) (n : Band G (p.v (c.A ∪ j))),
          z.toScreen.Roll s l ∧
          Tickets G r z J j (t.arity j) (p.mul B j (B ∪ j)) (δ*(l*u)) ∧
          l*u*(P (a+t.width j) - δ) ≤ n.span ∧
          Kiln.Side n z.toScreen (Palet.plug x.val (p.mul (c.A ∪ j) y (B ∪ j))) (δ*(l*u))

/-- Gate corners with slab insertion estimate.
`v` is the fast rate, `e` insertion error, `tol` filling tolerance.
Both in unit fractions. -/
def Glaze (A : Badges) (a : ℝ) (t : Tuning) (u h δ v e tol : ℝ) : Prop :=
  ∃ H : G.c.Cut (p.v c.A), G.Slim h H ∧ Rime G p P c a t u h δ H ∧
    ∀ (E : N), G.rank E = 1 → ∀ S : G.c.Cut (p.v c.A ⊗ₒ E), G.Slim h S →
      (G.c.size (⊤ : G.c.Cut (p.v c.A ⊗ₒ E)) - G.c.size (S ⊔ G.c.wr H E)
        ≤ h*u*tol) →
      G.SlimHall h (p.mul A c.A (A ∪ c.A)) S (e*v)

/-! ### Legacy rents -/

def flat (g : ℝ) : Tuning := ⟨fun _ => 1, fun _ => g⟩

lemma flat_debt (g : ℝ) (J : Finset Badges) :
    (flat g).debt J = J.card*g := by
  simp [Tuning.debt, flat, Tuning.cost]

lemma Fee.flat_of {S : Shelf} {s L c a g} (h : S.Fee s L c a g) : Fee S s L c a (flat g) :=
  ⟨h.base, h.slots, h.width_base, h.grains, h.each, h.width_grains, h.lags, h.disj,
    h.pairs, fun _ _ => h.grain_pos, by rw [flat_debt]; exact h.surplus⟩

variable {G p P c} {J : Finset Badges} {j : Badges} {s : Stair G Badges X} {g : ℝ}

private def part (J : Finset Badges) (k : ℕ) : Finset Badges :=
  if h : k ≤ J.card then (Finset.exists_subset_card_eq h).choose else ∅

private lemma spec {k} (h : k ≤ J.card) : part J k ⊆ J ∧ (part J k).card = k := by
  rw [part, dite_eq_left h]
  exact (Finset.exists_subset_card_eq h).choose_spec

private def smallRail (s : Stair G Badges X) (J : Finset Badges) : Rail G X where
  toBand := s.toBand
  atK k := s.stripe (part J k)
  lower _ := s.lower _
  upper _ := s.upper _
  zero := by rw [Finset.card_eq_zero.mp (spec (Nat.zero_le J.card)).2, s.blank]

private lemma last : (smallRail s J).lastBand J.card = s.level J := by
  obtain ⟨a,b⟩ := spec (J := J) le_rfl
  simp [Rail.lastBand, smallRail, Finset.eq_of_subset_of_card_le a b.ge, Stair.level]

private lemma read_level (fair : s.Fair (flat g))
    {U : Finset Badges} {k} (h : k ≤ J.card) (e : U.card = k) :
    (smallRail s J).atK k = s.stripe U :=
  fair _ _ (by rw [flat_debt, flat_debt, e, (spec h).2])

private def wing (J : Finset Badges) (j : Badges) (k : ℕ) :=
  insert j (part (J.erase j) (k-1))

private lemma wing_spec (hj : j ∈ J) {k} (hk : k < J.card) :
    let U := wing J j (k+1)
    U ⊆ J ∧ j ∈ U ∧ U.card = k+1 ∧ (U.erase j).card = k := by
  obtain ⟨a,b⟩ := spec (show k ≤ (J.erase j).card by rw [Finset.card_erase_of_mem hj]; omega)
  have n : j ∉ part (J.erase j) k := fun h => Finset.notMem_erase _ _ (a h)
  simp only [wing, Nat.add_sub_cancel, Finset.card_insert_of_notMem n,
    Finset.erase_insert n, b]
  exact ⟨Finset.insert_subset hj (a.trans (Finset.erase_subset ..)), Finset.mem_insert_self ..,
    trivial, trivial⟩

private def smallScreen (d : Shutter G Badges Z) (J : Finset Badges) (j : Badges) :
    Screen G Z :=
  { d.toScreen with offK := fun k => d.win (wing J j k) 0, off_le := fun _ => d.always _ _ }

private lemma ticket_moves (fair : s.Fair (flat g)) (hj : j ∈ J)
    {d : Shutter G Badges Z} {f : Mor (X ⊗ₒ Y) Z} {e}
    (t : Tickets G s d J j 1 f e) :
    Kiln.Moves G (smallRail s J) (smallScreen d J j) J.card f e := by
  constructor
  · obtain ⟨v,r,f⟩ := t 0 (Nat.zero_le _)
    refine ⟨v,r,⟨f.sends,f.base⟩, fun k hk => ?_⟩
    obtain ⟨a,b,_,c⟩ := wing_spec hj hk
    rw [read_level fair hk.le c]
    exact f.falls a b
  · obtain ⟨v,r,f⟩ := t 1 le_rfl
    refine ⟨v,r,⟨f.sends,f.base⟩, fun k hk => ?_, fun k hk => ?_⟩
    · obtain ⟨a,b,c,_⟩ := wing_spec hj hk
      rw [read_level fair hk c]
      exact f.later a b 0 Nat.zero_lt_one
    · obtain ⟨a,b,c,_⟩ := wing_spec hj hk
      rw [read_level fair hk c]
      exact f.detects a b

variable {a u h δ : ℝ}

lemma Rime.ice {H} (w : Rime G p P c a (flat g) u h δ H) :
    Ice G p P c a g u h δ H := by
  obtain ⟨s,l,b,e,f,r,fair,g₁,g₂,jobs⟩ := w
  rw [flat_debt, ← last] at g₂
  refine ⟨s,l,b,e,f,smallRail r c.G,g₁,g₂,fun j hj => ?_⟩
  obtain ⟨d,m,t⟩ := jobs j hj
  exact ⟨smallScreen d c.G j, ⟨m.tall,m.next⟩, ticket_moves fair hj t⟩

lemma Lava.coal {y} (w : Lava G p P c y a (flat g) u δ) :
    Coal G p P c y a g u δ := by
  obtain ⟨s,l,b,e,f,r,x,fair,g₁,g₂,hx,jobs⟩ := w
  rw [flat_debt, ← last] at g₂
  refine ⟨s,l,b,e,f,smallRail r (c.G.erase y),x,g₁,g₂,hx,fun j hj => ?_⟩
  obtain ⟨d,n,m,t,gn,h⟩ := jobs j hj
  exact ⟨smallScreen d (c.G.erase y) j, n, ⟨m.tall,m.next⟩, ticket_moves fair hj t,
    gn, ⟨⟨h.sends,h.base⟩,h.shifts,h.detects⟩⟩

lemma Glaze.frost {A v e tol} (w : Glaze G p P c A a (flat g) u h δ v e tol) :
    Frost G p P c A a g u h δ v e tol := by
  obtain ⟨H,h,i,t⟩ := w
  exact ⟨H,h,i.ice,t⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Strings
