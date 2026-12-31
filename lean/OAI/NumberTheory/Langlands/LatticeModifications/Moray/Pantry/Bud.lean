module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Punch

/-!
# Mint-by-mint criterion. Empty-plaque witness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Moray

open Filigree Wall Supply KH Filter PIT
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {g : Rise l Unit} {y : ℕ → S.QuakeShape}
  {K : Set S.clock.Color} {t : Terrain l y} {f : Face} {j : ℕ}
  {A : WireSys B.N} {D : Daylight S} {r : Reservoir}

namespace Pantry

variable {P : Pantry g} {v : S.FanMap} {e : A.Emb o.sys}

/-- An individual point test admitted into the horizontal layer.
The horizontal opal need not be fixed in advance. -/
def Bud (P : Pantry g) (D : Daylight S)
    (K : Set S.clock.Color) (t : Terrain l y) (f : Face) (j : ℕ)
    (e : A.Emb o.sys) (m : Sprig g) : Prop :=
  ∃ R : B.Opals S A,
    ∀ {I : Type} {U : UFrame I} {d : Deck U} {u : Face}, Berth t f u d →
      ∀ {x b A n}, Tier d f 3 x A n → XP.Live f (P.rate D K) x b → 0 < b →
        WaxYears d (fun _ => t) (m.fleck (fun _ => t) j) b
          (fun i => (get e R) b (glyph d A i))

lemma draw {M : Type} [Countable M] (s : Coffer g M)
    (cut : s.Cut (P.L.toll v) P.Y)
    (bud : ∀ m, P.Bud D K t f j e (s.mint m)) : P.PointDraw D K t f j v e := by
  unfold Bud at bud
  choose ρ h using bud
  refine ⟨_, inferInstance, s, ρ, cut, ?_⟩
  intro I U d u b x b' T n tier live pos m
  exact h m b tier live pos

lemma draw_empty (hv : v.front = ∅) (ok : P.Valid r) : P.PointDraw D K t f j v e := by
  have zero d x : P.L.toll v d x ≤ 0 := by
    let := (l.setting Unit).action
    apply lens_le_iff.mpr
    refine ⟨le_rfl,?_⟩
    rintro _ _ _ _ ⟨_,h,_⟩
    rw [hv] at h
    exact h.elim
  obtain ⟨M,_,s,cut⟩ := ok.admits.coffer v
  let gem : Gem g Empty := ⟨s.gem.base,Empty.elim,Empty.elim⟩
  refine draw ⟨gem,s.thrum⟩ ⟨cut.mono,fun m => m.elim,fun m => m.elim,?_⟩ (fun m => m.1.elim)
  intro _ _ _ _
  exact ⟨∅,Set.finite_empty,1,zero_lt_one,fun d _ => ⟨0,fun x τ h =>
    False.elim ((not_lt_of_ge (zero d x)) (h.1.trans h.2))⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Moray.Pantry
