module

public import OAI.NumberTheory.Langlands.Jensen.Curve
import Mathlib.Order.Zorn

/-!
# Maximal admissible alphabets
-/

public section

namespace OAI.NumberTheory.Langlands.Rack.Word

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} {S : LMS C}
variable {H : (Ω → ℝ) → Prop}

private theorem more {g h : Gens S Ω} {A} {x : Ω → S A} (hx : Word H S g x) (le : g ≤ h) :
    Word H S h x :=
  hx.subst fun h => .var (le _ h)

theorem compact_gens {I : Type*} [Nonempty I] {g : I → Gens S Ω} (hd : Directed (· ≤ ·) g)
    {A} {x : Ω → S A} (h : Word H S (⨆ i, g i) x) :
    ∃ i, Word H S (g i) x := by
  induction h with
  | var hx =>
    rw [iSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion] at hx
    exact hx.imp fun _ hi => .var hi
  | const z => exact ⟨Classical.ofNonempty, .const z⟩
  | act e _ ih => exact ih.imp fun _ => .act e
  | shift hh _ ih => exact ih.imp fun _ => .shift hh
  | sum hs _ _ hx hy =>
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    obtain ⟨k,hik,hjk⟩ := hd i j
    exact ⟨k, .sum hs (hi.more hik) (hj.more hjk)⟩
  | mul _ _ hx hy =>
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    obtain ⟨k,a,b⟩ := hd i j
    exact ⟨k,.mul (hi.more a) (hj.more b)⟩

end OAI.NumberTheory.Langlands.Rack.Word

namespace OAI.NumberTheory.Langlands.Jensen

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {U : Set (BLine K)}

theorem on_iSup {I : Type*} [Nonempty I] {g : I → Rack.Gens S K} (hd : Directed (· ≤ ·) g)
    (hs : ∀ i, On S U (g i)) : On S U (⨆ i, g i) where
  reg hx := by
    rw [iSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion] at hx
    obtain ⟨i,h⟩ := hx
    exact (hs i).reg h
  rank hx := by
    rw [iSup_apply, Set.iSup_eq_iUnion, Set.mem_iUnion] at hx
    obtain ⟨i,h⟩ := hx
    exact (hs i).rank h
  test hp _ _ hx y := by
    obtain ⟨i,h⟩ := hx.compact_gens hd
    exact (hs i).test hp h y

theorem On.exists_maximal {g : Rack.Gens S K} (h : On S U g) :
    ∃ m, g ≤ m ∧ Maximal (On S U) m := by
  apply zorn_le_nonempty₀ {x | On S U x} _ g h
  intro c hc hd x hx
  have : Nonempty c := ⟨⟨x,hx⟩⟩
  refine ⟨⨆ i : c, i.val, on_iSup ?_ (fun i => hc i.2), fun y hy => ?_⟩
  · exact IsChain.directed (f := id) hd
  · exact le_iSup (fun i : c => i.val) ⟨y,hy⟩

end OAI.NumberTheory.Langlands.Jensen
