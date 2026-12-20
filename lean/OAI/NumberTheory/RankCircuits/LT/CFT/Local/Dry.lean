module
public import Mathlib.Algebra.BigOperators.Pi

public import OAI.NumberTheory.RankCircuits.LT.CFT.Local.Index

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT.Local

open scoped Classical

variable {G A : Type} [Group G] [Fintype G] [AddCommGroup A]
    {σ : G}

@[expose] def shift (g : G) (a : G → A) (h : G) := a (g⁻¹*h)

lemma shift_sum (a : G → A) (h : G) :
    (∑ g : G, shift g a) h = ∑ g : G, a g := by
  rw [Finset.sum_apply]
  exact (((Equiv.inv G).trans (Equiv.mulRight h)).sum_comp a)

omit [Fintype G] [AddCommGroup A] in
lemma constant (gen : ∀ g, g ∈ Subgroup.zpowers σ)
    (f : G → A) (e : ∀ g, f (σ*g) = f g) (g : G) : f g = f 1 := by
  obtain ⟨i, rfl⟩ := gen g
  change f (σ ^ i) = _
  induction i using Int.induction_on with
  | zero => simp
  | succ _ ih => rwa [add_comm, zpow_add, zpow_one, e]
  | pred _ ih =>
    rw [← e]
    rwa [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, mul_inv_cancel_left]

lemma invariant (gen : ∀ g, g ∈ Subgroup.zpowers σ)
    (a : G → A) (ha : a = shift σ a) :
    ∃ b, ∑ g : G, shift g b = a := by
  refine ⟨Pi.single 1 (a 1), funext fun h => ?_⟩
  rw [shift_sum, constant gen a _ h]
  · simp [Pi.single_apply]
  · intro g
    simpa [shift] using congrFun ha (σ*g)

lemma coboundary (gen : ∀ g, g ∈ Subgroup.zpowers σ)
    (a : G → A) (ha : ∑ g, shift g a = 0) :
    ∃ b, b - shift σ b = a := by
  let d : (G → A) →+ (G → A) := {
    toFun b := b - shift σ b
    map_zero' := sub_self _
    map_add' x y := add_sub_add_comm x y _ _ }
  let q := QuotientAddGroup.mk' d.range
  suffices q a = 0 from (QuotientAddGroup.eq_zero_iff _).mp this
  have c (x : A) (g : G) : q (Pi.single g x) = q (Pi.single 1 x) := by
    refine constant gen (fun h => q (Pi.single h x)) ?_ g
    intro h
    have key : d (Pi.single h x) = Pi.single h x - Pi.single (σ*h) x := by
      change Pi.single h x - shift σ (Pi.single h x) = _
      congr 1
      funext k
      simp [shift, Pi.single_apply, inv_mul_eq_iff_eq_mul]
    symm
    rw [← sub_eq_zero, ← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_, key⟩
  have e : a = ∑ g, Pi.single g (a g) := by
    funext x; rw [Finset.sum_apply, Fintype.sum_pi_single]
  have ta : ∑ g, a g = 0 := by rw [← shift_sum a 1, ha]; rfl
  rw [e, map_sum]
  simp_rw [fun g => c (a g) g]
  rw [← map_sum]
  convert map_zero q
  funext g
  simp [Finset.sum_apply, Pi.single_apply, ta]

lemma dry_regular (gen : ∀ g, g ∈ Subgroup.zpowers σ)
    {X : Type} [CommGroup X] {D N : X →* X} {U : Subgroup X}
    (f : (G → A) → X) (inj : Function.Injective f)
    (z : f 0 = 1)
    (image : ∀ x, x ∈ U ↔ ∃ a, f a = x)
    (d : ∀ a, D (f a) = f (a - shift σ a))
    (n : ∀ a, N (f a) = f (∑ g, shift g a)) :
    Dry D N U := by
  have mem (a) : f a ∈ U := (image _).mpr ⟨_, rfl⟩
  constructor
  all_goals
    intro x hx
    obtain ⟨a, rfl⟩ := (image _).mp hx
  · rw [d]; apply mem
  · rw [n]; apply mem
  · rw [n, ← z, inj.eq_iff]
    intro ha
    obtain ⟨b, hb⟩ := coboundary gen a ha
    exact ⟨f b, mem _, by rw [d, hb]⟩
  · rw [d, ← z, inj.eq_iff, sub_eq_zero]
    intro ha
    obtain ⟨b, hb⟩ := invariant gen a ha
    exact ⟨f b, mem _, by rw [n, hb]⟩
