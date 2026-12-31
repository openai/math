module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Escort

/-!
# Asymptotic price escorts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open Filter Supply KH Filigree

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop} {o : Outpost B}
  {I : Type} {U : UFrame I}
  {W : WireSys B.N}

open scoped _root_.Topology
variable {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {g : Rise l Unit}

structure Distant (d : Deck U) (t : Terrain l y) (f : Face) (j : ℕ)
    (a : District g) (rate : ℚ)
    (r : Ribbon o S) (e : W.Emb o.sys)
    (b : Banner B S W) (s : b.M → Sprig g) : Prop where
  reach {x z A n} : XP.Live f rate x z → 0 < z → Tier d f 3 x A n →
    Tendsto (fun i => rdist (b.opal.visit e z (glyph d A i)) (r z (glyph d A i)) /
      t.unit B.gears (glyph d A i)) U.f (𝓝 0)
  lights m : Candle a.Y (s m) ∧ Earns a.toll (s m)
  wax {x z A n} : XP.Live f rate x z → 0 < z → Tier d f 3 x A n →
    ∀ m, WaxYears d (fun _ => t) ((s m).fleck _ j) z
      (fun i => (b.stamp m).visit e z (glyph d A i))
  cover {x z A n} : XP.Live f rate x z → 0 < z → Tier d f 3 x A n →
    ∀ ε : ℝ, 0 < ε → ∃ L, ∀ᶠ i in U.f,
      gap (b.opal z (glyph d A i)) (b.ink L z (glyph d A i)) ≤
        ε * t.unit B.gears (glyph d A i)

lemma Escort.distant {d : Deck U} {t : Terrain l y} {f j} {a : District g}
    {rate r} {e : W.Emb o.sys} {b s}
    (q : Escort d t f j a rate r e b s) :
    Distant d t f j a rate r e b s where
  lights := q.lights
  wax := q.wax
  cover := q.cover
  reach := by intro _ _ _ _ _ _ _; simp [q.visit]

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
