module

public import OAI.NumberTheory.RankCircuits.XL.Auto.SymH

/-!
# Targets: finiteness and Ihara

Records goals.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

/-- Finite width at fixed level and denominator, and torsion property. -/
class Width : Prop where
  torsion_symbol (p : Primes) (s : Symb (Divs p)) :
    ∃ n : ℕ, (p.val ^ n : ℕ) • s = 0
  finite_symbol (p : Primes) {L : Level} (h : L.Good) (n : ℕ) :
    {s : Symb (Divs p) | Fixed L s ∧ (p.val ^ n : ℕ) • s = 0}.Finite

lemma SymH.torsion [Width] {p : Primes} {t} (x : SymH p t) :
    ∃ n : ℕ, (p.val ^ n : ℕ) • x = 0 := by
  obtain ⟨n,e⟩ := Width.torsion_symbol _ x.val
  exact ⟨n, SymH.val_injective (by rw [map_nsmul,e,map_zero])⟩

lemma SymH.finite [Width] (p : Primes) (t) {L : Level} (h : L.Good) (n : ℕ) :
    {x : SymH p t | Fixed L x ∧ (p.val ^ n : ℕ) • x = 0}.Finite := by
  refine ((Width.finite_symbol p h n).preimage
    (SymH.val_injective (t := t)).injOn).subset ?_
  rintro x ⟨u,e⟩
  exact ⟨(SymH.fixed_val ..).mpr u, by rw [← map_nsmul,e,map_zero]⟩


/-- No localized vectors invariant under the determinant-one group at a place. -/
class Ihara : Prop where
  vanish {p : Primes} {t} (d : Diagnostic p t) (q : Primes)
      (s : Symb (Divs p)) (l : Localized p t s)
      (h : ∀ g : Gq q, g.det = 1 → hereG q g • s = s) : s = 0
  inject {p : Primes} {t} (d : Diagnostic p t) (q : Primes)
      {s u : Symb (Divs p)} (l : Localized p t s)
      (hs : Sph q s) (hu : Sph q u) (e : s + Wq q 1 • u = 0) : s = 0 ∧ u = 0

lemma SymH.ihara [Ihara] {p : Primes} {t} (d : Diagnostic p t) (q : Primes)
    {x y : SymH p t} (hx : Sph q x) (hy : Sph q y)
    (e : x + Wq q 1 • y = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨a,b⟩ := Ihara.inject d q x.localized_val
    ((x.sph_val q).mpr hx) ((y.sph_val q).mpr hy)
    (by rw [← SymH.val_shift, ← map_add, e, map_zero])
  exact ⟨SymH.val_injective (by simp [a]), SymH.val_injective (by simp [b])⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
