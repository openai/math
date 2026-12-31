module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape.Bilateral

/-!
# Plinths made from a mold

For the packing applications, including for common readings. A mold is
set on each slot *once*, so that every assay location on that slot has
the same geometry.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open FieldSetup
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {a : S.QuakeShape}

@[ext]
structure Mold (_a : S.QuakeShape) where
  reading : S.Reading
  base : S.clock.Osc → ℝ

namespace Mold

variable {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type*} {v : I → Venue l y} {k : ℕ}

abbrev cone (M : Mold a) (p : Nat.Primes) := a.cone M.reading p

structure Bilateral (M : Mold a) (p : Nat.Primes) (fee : ℝ) : Prop where
  accepts (s) : a.Accepts M.reading s
  clear : a.Clear M.reading p fee M.base

lemma exists_bilateral (h : a.Ordinary ∨ ∃ i j, a.Adjacent i j) (p : Nat.Primes) (fee : ℝ) :
    ∃ M : Mold a, M.Bilateral p fee := by
  obtain ⟨w, hw⟩ := a.exists_bilateral h
  obtain ⟨z, hz⟩ := (hw false).exists_clear p fee
  exact ⟨⟨w, z⟩, hw, hz⟩

lemma Bilateral.mono {M : Mold a} {f g : ℝ} (h : M.Bilateral p f) (hle : g ≤ f) :
    M.Bilateral p g :=
  ⟨h.accepts, h.clear.mono_margin hle⟩

open Scope.Quake


variable (M : Mold (y k))
  (x : ∀ i, Option ((v i).quake k).Pair)
  (Ω : Jordan (Offset.Haar S.n F S.b))

def plinth : Plinth v k where
  reading := M.reading
  base := M.base
  mask := Ω
  root i := (x i).map (Pair.loupe M.reading)

lemma plinth_cone : (M.plinth x Ω).cone = M.cone p := rfl

lemma plinth_area : (M.plinth x Ω).area = (Offset.Haar S.n F S.b).real Ω := rfl

lemma plinth_root (i) {z} (h : z ∈ x i) :
    z.loupe M.reading ∈ (M.plinth x Ω).root i := by
  change _ ∈ Option.map _ (x i)
  rw [h]
  rfl

lemma mem_zone (i d) {z w} (h : z ∈ x i) :
    w ∈ (M.plinth x Ω).zone i d ↔
      w ∈ (z.loupe M.reading).shell (M.base + d) ∧
      w.label ∈ (z.loupe M.reading).addr '' Ω :=
  (M.plinth x Ω).mem_zone (M.plinth_root x Ω i h)

end Mold
end OAI.NumberTheory.Langlands.LatticeModifications

