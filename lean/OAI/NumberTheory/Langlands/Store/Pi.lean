module

public import OAI.NumberTheory.Langlands.StorageBasic
public import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Choose

/-!
# Product store

All region conditions pointwise. Useful also as support administration for
ultraproducts without requiring quotient supports.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Store

variable {ι : Type*} (S : ι → Store)

private theorem realized (i : ι) (r : (S i).Region) :
    ∃ t : (j : ι) → (S j).Region, t i = r := by
  classical
  exact ⟨Function.update ⊥ i r, Function.update_self ..⟩

/-- Product store. -/
@[instance_reducible]
def pi : Store where
  Region := (i : ι) → (S i).Region
  Move := (i : ι) → (S i).Move
  act m r i := (S i).act (m i) (r i)
  act_bot m := funext fun i => (S i).act_bot (m i)
  act_sup m r t := funext fun i => (S i).act_sup (m i) (r i) (t i)
  act_inf m r t := funext fun i => (S i).act_inf (m i) (r i) (t i)
  act_injective m _ _ e := funext fun i => (S i).act_injective (m i) (congrFun e i)
  one_act r := funext fun i => (S i).one_act (r i)
  mul_act m n r := funext fun i => (S i).mul_act (m i) (n i) (r i)
  move_ext h := by
    funext i
    apply (S i).move_ext
    funext r
    obtain ⟨t, rfl⟩ := realized S i r
    exact congrFun (congrFun h t) i
  Tiny r := ∀ i, (S i).Tiny (r i)
  tiny_bot i := (S i).tiny_bot
  tiny_mono h ht i := (S i).tiny_mono (h i) (ht i)
  tiny_sup hr ht i := (S i).tiny_sup (hr i) (ht i)
  tiny_act m _ hr i := (S i).tiny_act (m i) (hr i)
  split := by
    choose m n h using fun i => (S i).split
    exact ⟨m, n, fun _ h₁ h₂ i => h i (h₁ i) (h₂ i)⟩
  fresh m _ hr := by
    choose n h using fun i => (S i).fresh (m i) (hr i)
    exact ⟨n, h⟩
  glue' {r m n} hd := by
    have h (i : ι) : Disjoint ((S i).act (m i) (r i)) ((S i).act (n i) (r i)ᶜ) :=
      disjoint_iff.mpr (congrFun (disjoint_iff.mp hd) i)
    choose k hm hn using fun i => (S i).glue (h i)
    exact ⟨k, fun _ ht => funext fun i => hm i _ (ht i), fun _ ht => funext fun i => hn i _ (ht i)⟩
  extend' m _ hr := by
    choose k l hk hl hm hn using fun i => (S i).extend (m i) (hr i)
    exact ⟨k, l, funext hk, funext hl, fun _ ht => funext fun i => hm i _ (ht i),
      fun _ ht => funext fun i => hn i _ (ht i)⟩

variable {S} {r : (pi S).Region} {m n : (pi S).Move}

theorem pi_tiny : (pi S).Tiny r ↔ ∀ i, (S i).Tiny (r i) := Iff.rfl

theorem pi_act_apply (m : (pi S).Move) (r : (pi S).Region) (i) :
    (pi S).act m r i = (S i).act (m i) (r i) := rfl

theorem pi_agree : (pi S).Agree r m n ↔ ∀ i, (S i).Agree (r i) (m i) (n i) := by
  refine ⟨?_, fun h _ ht => funext fun i => h i _ (ht i)⟩
  intro h i t ht
  obtain ⟨s, rfl⟩ := realized S i t
  rw [← inf_eq_left.mpr ht]
  exact congrFun (h (s ⊓ r) inf_le_right) i

theorem pi_bank : (pi S).Bank r ↔ ∀ i, (S i).Bank (r i) := by
  constructor
  · rintro ⟨m, hm⟩ i
    exact ⟨_, hm i⟩
  · intro h
    choose m hm using h
    exact ⟨m, hm⟩

instance [∀ i, DirectedStore (S i)] : DirectedStore (pi S) where
  directed s h := by
    choose t ht hs using fun i =>
      DirectedStore.directed (S := S i) (fun n => s n i) (fun n => h n i)
    exact ⟨t, ht, fun n i => hs i n⟩

end OAI.NumberTheory.Langlands.Store
