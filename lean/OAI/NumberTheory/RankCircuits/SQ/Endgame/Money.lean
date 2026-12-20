module

public import OAI.NumberTheory.RankCircuits.SQ.Relay.Open

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng

open Growth NSA Tally HX
open scoped Classical

set_option synthInstance.maxSize 4096


/-- At most, allowing little-o error at given size.
When size zero means exactly at most. -/
@[trop_unfold]
def Leeway (a x y : ℝˢ) := x ≤ y ∨ x-y ≺ a
scoped notation:50 x:51 " ≲[" a "] " y:51 => Leeway a x y

/-- Equal, allowing little-o error. -/
@[trop_unfold]
def Nearby (a x y : ℝˢ) := x = y ∨ x-y ≺ a
scoped notation:50 x:51 " ≐[" a "] " y:51 => Nearby a x y

variable {a x y z : ℝˢ}

theorem Leeway.trans (h : x ≲[a] y) (k : y ≲[a] z) : x ≲[a] z := by xtrop
theorem Nearby.le (h : x ≐[a] y) : x ≲[a] y := by xtrop
theorem Nearby.ge (h : x ≐[a] y) : y ≲[a] x := by xtrop

variable {I : Type*}

@[implicit_reducible]
def ascendSum {r : ℝˢ → ℝˢ → Prop} (nil : r 0 0)
    (add : ∀ {a b c d}, r a b → r c d → r (a+c) (b+d))
    (s : Finset I) : Ascend s.sum r where
  Along p := ∀ i ∈ s, p i
  surely f i _ := f i
  lift _ {_ _} _ _ e := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact nil
    | @insert i s n ih =>
      rw [Finset.sum_insert n,Finset.sum_insert n]
      exact add (e i (Finset.mem_insert_self ..))
        (ih trivial trivial (fun j m => e j (Finset.mem_insert_of_mem m)))

scoped instance (a) (s : Finset I) : Ascend s.sum (Leeway a) :=
  ascendSum (by xtrop) (by intros; xtrop) s

scoped instance (a) (s : Finset I) : Ascend s.sum (Nearby a) :=
  ascendSum (by xtrop) (by intros; xtrop) s

variable {m : Scale} {f : I → ℝˢ}

theorem lower_sum (h : ∀ i, m.Mod (min (f i) 0)) (s : Finset I) :
    m.Mod (min ((∑ i ∈ s, f i)) 0) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; xtrop only
  | @insert i s n ih => rw [Finset.sum_insert n]; xtrop only [h i,ih]

theorem upper_sum (h : ∀ i, m.Mod (max (f i) 0)) (s : Finset I) :
    m.Mod (max ((∑ i ∈ s, f i)) 0) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; xtrop only
  | @insert i s n ih => rw [Finset.sum_insert n]; xtrop only [h i, ih]

theorem growth_sum (s : Finset I) (h : ∀ i, f i ≼ a) : (∑ i ∈ s, f i) ≼ a := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; xtrop only
  | @insert i s n ih => rw [Finset.sum_insert n]; xtrop only [h i, ih]

theorem tiny_sum (s : Finset I) (h : ∀ i, m.Tiny (f i)) : m.Tiny (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; xtrop only
  | @insert i s n ih => rw [Finset.sum_insert n]; xtrop only [h i, ih]

variable [Fintype I]

theorem recover_mod (h : ∀ i, m.Mod (min (f i) 0))
    (g : m.Mod (max (∑ i, f i) 0)) (i) : m.Mod (f i) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at g
  xtrop only [g,h i,lower_sum h (Finset.univ.erase i)]

theorem recover_mod' (h : ∀ i, m.Mod (max (f i) 0))
    (g : m.Mod (min (∑ i, f i) 0)) (i) : m.Mod (f i) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at g
  xtrop only [g,h i,upper_sum h (Finset.univ.erase i)]

end OAI.NumberTheory.RankCircuits.SQ.Eng
