module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Bfold
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Threader

variable {H : Type*} [Group H]

private theorem count_flip [Finite H] (f g : H →* H)
    (exact_f : f.ker ≤ g.range) (complex : f.range ≤ g.ker) :
    g.ker ≤ f.range := by
  have size (h : H →* H) : Nat.card H = Nat.card h.range * Nat.card h.ker := by
    simpa only [Nat.card_congr (QuotientGroup.quotientKerEquivRange h).toEquiv] using
      h.ker.card_eq_card_quotient_mul_card_subgroup
  refine (Subgroup.eq_of_le_of_card_ge complex ?_).ge
  apply (mul_le_mul_iff_right₀ (Nat.card_pos (α := g.range))).mp
  rw [← size, size f, mul_comm _ (Nat.card f.ker)]
  exact mul_le_mul_left (Subgroup.card_le_of_le exact_f) _

abbrev spool (s : H →* H) := s.eqLocus (.id H)

/-- Respects conjugations by any member of H. -/
def Natural {s : H →* H} (X : spool s → H) : Prop :=
  ∀ (x y : spool s) (w : H), SemiconjBy w x.val y.val → SemiconjBy w (X x) (X y)

variable {s : H →* H} {X Y : spool s → H}

private theorem commutes (h : Natural X) (k : Natural Y) (x) : Commute (X x) (Y x) :=
  k x x _ (h x x x.val rfl).symm

theorem Natural.shift (h : Natural X) (hs : Function.Bijective s) : Natural (s ∘ X) := by
  intro x y w hw
  obtain ⟨w, rfl⟩ := hs.2 w
  refine (h x y w (hs.1 ?_)).map s
  have key (z : spool s) : s z = z := z.property
  simpa only [map_mul, key] using hw.eq

theorem Natural.fold (h : Natural X) (hs : Function.Bijective s) (n : ℕ) :
    Natural (fun x => bfold s n (X x)) := by
  induction n with
  | zero => intro x y w hw; simp [bfold_zero]
  | succ n ih =>
    simp only [bfold_succ', bfold_map_self]
    intro x y w hw
    exact (h x y _ hw).mul_right (ih.shift hs x y _ hw)

variable (s)

/-- Hypothesis: norm-one assignments are coboundaries. -/
def Shuttle (d : ℕ) : Prop :=
  ∀ X : spool s → H, Natural X → (∀ x, bfold s d (X x) = 1) →
    ∃ Y : spool s → H, Natural Y ∧ ∀ x, X x * s (Y x) = Y x

variable [Finite H] {d : ℕ}

private theorem pick (hs : Function.Bijective s) (cycle : ∀ x, s^[d] x = x)
    (h : Shuttle s d) :
    ∃ X : spool s → H, Natural X ∧ ∀ x, bfold s d (X x) = x := by
  let K : Subgroup (spool s → H) :=
    { carrier := Set.ofPred Natural
      one_mem' := fun _ _ _ _ => SemiconjBy.one_right _
      mul_mem' := fun hx hy a b w hw => (hx a b w hw).mul_right (hy a b w hw)
      inv_mem' := fun hx a b w hw => (hx a b w hw).inv_right }
  let diff : K →* K :=
    { toFun := fun x =>
        ⟨x.val * (s ∘ x.val)⁻¹, K.mul_mem x.property (K.inv_mem (Natural.shift x.property hs))⟩
      map_one' := Subtype.ext (funext fun a =>
        show 1 * (s 1)⁻¹ = 1 from by simp)
      map_mul' := fun x y => Subtype.ext (funext fun a => by
        change (x.val a * y.val a) * (s (x.val a * y.val a))⁻¹ =
          x.val a * (s (x.val a))⁻¹ * (y.val a * (s (y.val a))⁻¹)
        rw [map_mul, ((commutes x.property y.property a).map s).eq, mul_inv_rev]
        exact (commutes y.property (Natural.shift x.property hs) a).inv_right.mul_mul_mul_comm _ _) }
  let norm : K →* K :=
    { toFun := fun x => ⟨_, Natural.fold x.property hs d⟩
      map_one' := Subtype.ext (funext fun a =>
        show bfold s d 1 = 1 from (bfold_fixed (map_one s) d).trans (one_pow _))
      map_mul' := fun x y => Subtype.ext (funext fun a => by
        have nat (z : K) (i : ℕ) : Natural (s^[i] ∘ z.val) := by
          induction i with
          | zero => exact z.property
          | succ i ih => rw [Function.iterate_succ']; exact ih.shift hs
        exact bfold_mul s (x.val a) (y.val a)
          (fun i j => commutes (nat _ i) (nat _ j) a) d) }

  have lap : diff.ker ≤ norm.range := by
    refine count_flip norm diff ?_ ?_
    · intro x hx
      obtain ⟨Y, hY, e⟩ := h x x.property (fun a =>
        congrArg (fun z : K => z.val a) (show norm x = 1 from hx))
      exact ⟨⟨Y,hY⟩, Subtype.ext (funext fun a => (eq_mul_inv_iff_mul_eq.mpr (e a)).symm)⟩
    · rintro _ ⟨x, rfl⟩
      change diff (norm x) = 1
      refine Subtype.ext (funext fun a => ?_)
      apply mul_inv_eq_one.mpr
      have z := bfold_rotate s d (x.val a)
      rw [cycle] at z
      exact (mul_left_cancel (z.trans (commutes (norm x).property x.property a).eq)).symm

  let target : K := ⟨Subtype.val, fun _ _ _ => id⟩
  have yes : diff target = 1 := Subtype.ext (funext fun a => mul_inv_eq_one.mpr a.property.symm)
  obtain ⟨x,hx⟩ := lap yes
  exact ⟨x, x.property, fun a => congrArg (fun z : K => z.val a) hx⟩

/-- A uniform coupling of cyclic norm with ordinary conjugacy. -/
theorem spindle (hs : Function.Bijective s) (cycle : ∀ x, s^[d] x = x)
    (h : Shuttle s d) :
    ∃ π : Equiv.Perm (spool s × H), ∀ a,
      bfold s d (π a).2 = a.2⁻¹ * a.1.val * a.2 := by
  obtain ⟨X, nat, norm⟩ := pick s hs cycle h
  let f (a : spool s × H) := a.2⁻¹ * X a.1 * s a.2
  have result (a : spool s × H) : bfold s d (f a) = a.2⁻¹ * a.1.val * a.2 := by
    unfold f
    rw [bfold_action, norm, cycle]

  -- Coinciding outputs force a fixed intertwiner.
  have collide (a b : spool s × H) (hab : f a = f b) :
      b.2 * a.2⁻¹ ∈ spool s := by
    have inter : SemiconjBy (b.2 * a.2⁻¹) a.1.val b.1.val := by
      unfold SemiconjBy
      calc
        _ = b.2 * bfold s d (f a) * a.2⁻¹ := by rw [result]; group
        _ = _ := by rw [hab, result]; group
    change s _ = b.2 * a.2⁻¹
    apply mul_left_cancel (a := X b.1)
    rw [← (nat _ _ _ inter).eq, map_mul, map_inv]
    calc
      _ = b.2 * f b * (s a.2)⁻¹ := by unfold f; group
      _ = _ := by rw [← hab]; unfold f; group

  -- Complete to an injective permutation by recording relative to a
  -- representative.
  let rep := Function.invFun f
  let φ (a : spool s × H) : spool s × H :=
    (⟨_, collide (rep (f a)) a (Function.invFun_eq ⟨a, rfl⟩)⟩, f a)
  have injective : Function.Injective φ := by
    intro a b hab
    have e : f a = f b := congrArg Prod.snd hab
    have h₂ : a.2 = b.2 := by
      have z : a.2 * (rep (f a)).2⁻¹ = b.2 * (rep (f b)).2⁻¹ :=
        congrArg Subtype.val (congrArg Prod.fst hab)
      rw [e] at z
      exact mul_right_cancel z
    refine Prod.ext (Subtype.ext ?_) h₂
    have z := congrArg (bfold s d) e
    rw [result, result, h₂] at z
    exact mul_left_cancel (mul_right_cancel z)
  exact ⟨Equiv.ofBijective φ ⟨injective, Finite.surjective_of_injective injective⟩, result⟩

end Threader

end OAI.NumberTheory.RankCircuits.LT
