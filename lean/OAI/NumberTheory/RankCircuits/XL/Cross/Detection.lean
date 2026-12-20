module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Readout
public import OAI.NumberTheory.RankCircuits.XL.Auto.Palette

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)
open Filter

variable {r p : Primes}

theorem palette {A : Set (Hue r)} (h : A.Nonempty) :
    Palette (fun g x => hue r g x ∈ A) where
  exists_ok g := by
    obtain ⟨γ,k,rfl⟩ := factor_irat_ig g
    obtain ⟨z,hz⟩ := h
    obtain ⟨x,rfl⟩ := hue_surj r k z
    exact ⟨γ • x, by rwa [hue_map]⟩
  rat γ g x := by rw [hue_map]
  smooth := by
    filter_upwards [(Level.good_neat r).isOpen_ga.mem_nhds (Level.neat r).ga.one_mem]
      with a ha
    intro g x
    rw [hue_shift r (neat_gray r ha)]

theorem jumps_detect (r : Primes) (hp : 3 ≤ p.val)
    {t} (d : Diagnostic p t) {s : SymH p t} (hs : s ≠ 0) :
    ∃ k, jumpN r k s ≠ 0 := by
  by_contra! bad
  apply hs
  apply SymH.ext
  rw [map_zero, ← s.localized_val.proj_eq]
  have c : Palette (Red r) := palette (Set.singleton_nonempty ∞)
  apply c.proj_zero d
  intro g x y
  obtain ⟨γ,k,rfl⟩ := factor_irat_ig g
  obtain ⟨x,rfl⟩ := MulAction.surjective γ x
  obtain ⟨y,rfl⟩ := MulAction.surjective γ y
  rw [Red, Red, hue_map, hue_map, Symb.eqv]
  intro hx hy
  exact (jumpN_expansion r hp s k hx hy).match_of Totals.zero (fun γ => by rw [bad, smul_zero])

end OAI.NumberTheory.RankCircuits.XL.Cross
