module

public import OAI.NumberTheory.Langlands.StorageFinite
public import OAI.NumberTheory.Langlands.StoragePack
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Basic

/-!
# Colored slots

Concrete store of slots (color, serial number). Regions are sets; tiny means finite.
Moves are injections preserving colors. To organize region choices we can partition
the serial numbers into lanes (see `Routes`).

* `Slots.store κ`
* `Slots.book κ` finset charts
* `Slots.Kit` pack existence statement.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Slots

open scoped Ac
open Set

universe u

variable (κ : Type u)

abbrev Slot := κ × ℕ

/-- Color-preserving injection. -/
structure Move where
  toFun : Slot κ → Slot κ
  injective : Function.Injective toFun
  color (x) : (toFun x).1 = x.1

namespace Move

variable {κ}

instance : CoeFun (Move κ) (fun _ => Slot κ → Slot κ) := ⟨toFun⟩

@[ext]
theorem ext {m n : Move κ} (h : ∀ x, m x = n x) : m = n := by
  cases m; cases n
  congr
  exact funext h

instance : Monoid (Move κ) where
  one := ⟨id, Function.injective_id, fun _ => rfl⟩
  mul m n := ⟨m ∘ n, m.injective.comp n.injective, fun x => (m.color _).trans (n.color x)⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

@[simp] theorem one_apply (x : Slot κ) : (1 : Move κ) x = x := rfl
@[simp] theorem mul_apply (m n : Move κ) (x) : (m * n) x = m (n x) := rfl

/-- Apply an injection to serial numbers. -/
def serial (f : ℕ ↪ ℕ) : Move κ where
  toFun x := (x.1, f x.2)
  injective _ _ e := Prod.ext (Prod.mk.inj e).1 (f.injective (Prod.mk.inj e).2)
  color _ := rfl

theorem glue {r : Set (Slot κ)} {m n : Move κ} (h : Disjoint (m '' r) (n '' rᶜ)) :
    ∃ k : Move κ, EqOn k m r ∧ EqOn k n rᶜ := by
  classical
  have hne : ∀ x ∈ r, ∀ y ∉ r, m x ≠ n y := fun x hx y hy e =>
    disjoint_left.mp h ⟨x, hx, e⟩ ⟨y, hy, rfl⟩
  refine ⟨⟨fun x => if x ∈ r then m x else n x, ?_, ?_⟩,
    fun _ hx => ite_eq_left hx, fun _ hx => ite_eq_right hx⟩
  · intro x y
    dsimp only
    split <;> split <;> rename_i hx hy <;> intro e
    · exact m.injective e
    · exact (hne x hx y hy e).elim
    · exact (hne y hy x hx e.symm).elim
    · exact n.injective e
  · intro x
    split
    · exact m.color x
    · exact n.color x

def swap [DecidableEq (Slot κ)] {x y : Slot κ} (h : x.1 = y.1) : Move κ where
  toFun := Equiv.swap x y
  injective := (Equiv.swap x y).injective
  color z := by
    by_cases hx : z = x
    · rw [hx, Equiv.swap_apply_left, h]
    by_cases hy : z = y
    · rw [hy, Equiv.swap_apply_right, h]
    rw [Equiv.swap_apply_of_ne_of_ne hx hy]

theorem extend (m : Move κ) {r : Set (Slot κ)} (hr : r.Finite) :
    ∃ k l : Move κ, k * l = 1 ∧ l * k = 1 ∧
      EqOn k m r ∧ EqOn k id (r ∪ m '' r)ᶜ := by
  classical
  induction r, hr using Set.Finite.induction_on with
  | empty => exact ⟨1, 1, rfl, rfl, fun _ hx => hx.elim, fun _ _ => rfl⟩
  | @insert x r hx _ ih =>
    obtain ⟨k, l, hk, hl, hr, hc⟩ := ih
    let s : Move κ := swap ((k.color x).trans (m.color x).symm)
    have ss : s * s = 1 :=
      Move.ext (fun y => Equiv.swap_apply_self (k x) (m x) y)
    refine ⟨s * k, l * s, ?_, ?_, ?_, ?_⟩
    · rw [← mul_assoc, mul_assoc s k, hk, mul_one, ss]
    · rw [← mul_assoc, mul_assoc l s, ss, mul_one, hl]
    · rintro y (rfl | hy)
      · exact Equiv.swap_apply_left ..
      · have hyx : y ≠ x := fun e => hx (e ▸ hy)
        rw [← hr hy]
        exact Equiv.swap_apply_of_ne_of_ne
          (k.injective.ne hyx) (by rw [hr hy]; exact m.injective.ne hyx)
    · intro y hy
      have he : k y = y :=
        hc (fun h => hy (union_subset_union (subset_insert ..)
          (image_mono (subset_insert ..)) h))
      have hyx : y ≠ x := fun e => hy (Or.inl (Or.inl e))
      refine Eq.trans ?_ he
      exact Equiv.swap_apply_of_ne_of_ne (k.injective.ne hyx)
        (fun e => hy (Or.inr ⟨x, Or.inl rfl, e.symm.trans he⟩))

theorem split : ∃ m n : Move κ, Disjoint (m '' univ) (n '' univ) := by
  refine ⟨serial ⟨fun a => a + a, ?_⟩, serial ⟨fun a => a + a + 1, ?_⟩, ?_⟩
  · intro x y e; dsimp only at e; omega
  · intro x y e; dsimp only at e; omega
  · rw [Set.disjoint_left]
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, e⟩
    have : y.2 + y.2 + 1 = x.2 + x.2 := (Prod.mk.inj e).2
    omega

theorem fresh (m : Move κ) {r : Set (Slot κ)} (hr : r.Finite) :
    ∃ n : Move κ, n '' univ ⊆ m '' univ \ r := by
  obtain ⟨N, hN⟩ := ((hr.preimage m.injective.injOn).image Prod.snd).bddAbove
  let s : Move κ := serial ⟨fun a => N.succ + a, fun _ _ => Nat.add_left_cancel⟩
  refine ⟨m * s, ?_⟩
  rintro _ ⟨x, -, rfl⟩
  refine ⟨⟨_, mem_univ (s x), rfl⟩, fun h => ?_⟩
  have : N.succ + x.2 ≤ N := hN ⟨s x, h, rfl⟩
  omega

end Move

/-- Concrete store. -/
abbrev store : Store where
  Region := Set (Slot κ)
  Move := Move κ
  act m r := m '' r
  act_bot _ := image_empty _
  act_sup _ _ _ := image_union _ _ _
  act_inf m _ _ := image_inter m.injective
  act_injective m := image_injective.mpr m.injective
  one_act _ := image_id _
  mul_act m n r := (image_image m n r).symm
  move_ext {m n} h := Move.ext fun x => by
    have he : m '' {x} = n '' {x} := congrFun h _
    simpa using he
  Tiny := Set.Finite
  tiny_bot := finite_empty
  tiny_mono h ht := ht.subset h
  tiny_sup := Set.Finite.union
  tiny_act _ _ hr := hr.image _
  split := Move.split
  fresh := Move.fresh
  glue' h := by
    obtain ⟨k, hk, hk'⟩ := Move.glue h
    exact ⟨k, fun _ ht => (hk.mono ht).image_eq, fun _ ht => (hk'.mono ht).image_eq⟩
  extend' m _ hr := by
    obtain ⟨k, l, hk, hl, h, h'⟩ := Move.extend m hr
    exact ⟨k, l, hk, hl, fun _ ht => (h.mono ht).image_eq, fun _ ht => (h'.mono ht).image_eq⟩

instance : (store κ).Pulls where
  pull {m t} ht hm := by
    change Move κ at m
    change Set (Slot κ) at t
    change t.Finite at ht
    change t ⊆ m '' univ at hm
    rw [image_univ] at hm
    exact ⟨_, ht.preimage m.injective.injOn, image_preimage_eq_of_subset hm⟩

theorem agree_iff (r : Set (Slot κ)) (m n : Move κ) :
    (store κ).Agree r m n ↔ EqOn m n r := by
  refine ⟨fun h x hx => ?_, fun h _ ht => (h.mono ht).image_eq⟩
  have he : m '' {x} = n '' {x} := h _ (singleton_subset_iff.mpr hx)
  simpa using he

/-- Finite-set charts. -/
abbrev book : ChartBook (store κ) where
  Chart := Finset (Slot κ)
  loc i := (i : Set (Slot κ))
  tiny i := i.finite_toSet
  exists_loc {r} hr := by
    change Set.Finite (show Set (Slot κ) from r) at hr
    exact ⟨_, hr.coe_toFinset⟩
  empty := ∅
  loc_empty := Finset.coe_empty

variable {κ}

abbrev single (x : Slot κ) : (book κ).Chart := ({x} : Finset _)

universe v

/-- Existence of packs with prescribed battery colors. -/
class Kit : Prop where
  exists_pack {κ : Type u} {N : Ac.{v}} [Tensor N] (f : κ → N) :
    ∃ K : PackOn (book κ) N, ∀ x, Nonempty (IsoA (K.bat (single x)) (f x.1))

variable {N : Ac.{v}} [Tensor N] (f : κ → N)

/-- A pack from the prescribed colors. -/
noncomputable def pack [Kit.{u,v}] : PackOn (book κ) N := (Kit.exists_pack f).choose

theorem pack_single [Kit.{u,v}] (x : Slot κ) :
    Nonempty (IsoA ((pack f).bat (single x)) (f x.1)) :=
  (Kit.exists_pack f).choose_spec x

/-- Criterion for mass-one batteries. -/
theorem small (K : PackOn (book κ) N) {r : N → ℝ}
    (hi : ∀ {X Y : N}, IsoA X Y → r X = r Y)
    (ht : ∀ X Y, r (X ⊗ₒ Y) = r X * r Y) (hu : r (tUnit N) = 1)
    (hs : ∀ x, r (K.bat (single x)) = 1) : K.Small r := by
  classical
  intro (i : Finset (Slot κ))
  induction i using Finset.induction_on with
  | empty => exact (hi K.unit.symm).trans hu
  | @insert x i hx ih =>
    have h : (book κ).Split (single x) i (insert x i : Finset _) := by
      change (store κ).Split (↑({x} : Finset _) : Set (Slot κ)) (↑i : Set _)
        (↑(insert x i) : Set (Slot κ))
      rw [Finset.coe_singleton, Finset.coe_insert]
      exact ⟨Set.disjoint_singleton_left.mpr hx, singleton_union⟩
    rw [hi (K.join h).symm, ht, hs, ih, one_mul]

end OAI.NumberTheory.Langlands.Slots
