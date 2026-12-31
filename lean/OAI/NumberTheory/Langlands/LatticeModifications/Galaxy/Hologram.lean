module

public import OAI.NumberTheory.Langlands.LatticeModifications.Galaxy.Duty
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Pantry.Taffy

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Galaxy
open Moray Filigree Wall Supply KH Filter
open scoped _root_.Topology
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {g : Rise l Unit} {y : ℕ → S.QuakeShape}
  {K : Set S.clock.Color} {t : Terrain l y} {f : Face} {j : ℕ}
  {M E : WireSys B.N}

variable (G : Galaxy M E) (R : B.Opals S E)

def holo : B.Opals S M :=
  fun b w => G.hull (R b w)

def duty {p : Nat.Primes} {l : S.Scope p} (t : Terrain l y) (b : ℚ) (w : Sigils) : ℝ :=
  G.tax (R b w) / t.unit B.gears w

variable {R} {P : Pantry g} {D : Daylight S} {r : Reservoir}
  {v : S.FanMap} {e : E.Emb o.sys}

lemma holo_clear
    (h : P.Clear D r K t f j v (get e R))
    (low : ∀ {I : Type} {U : UFrame I} {d : Deck U} {u}, Berth t f u d →
      ∀ {x b A n}, Tier d f 3 x A n → XP.Live f (P.rate D K) x b → 0 < b →
        Tendsto (fun i => G.duty R t b (glyph d A i)) U.f (𝓝 0)) :
    P.Clear D r K t f j v (get (e.comp G.inc) (G.holo R)) := by
  refine ⟨h.toGate,?_⟩
  intro I U d u age
  obtain ⟨zero,m,s,k,cut,use⟩ := h.paid age
  refine ⟨?_,m,s,k,cut,?_⟩
  · intro i w
    have z : R 0 w = ⊥ :=
      e.injective ((zero i w).trans e.app_bot.symm)
    change (e.comp G.inc) (G.hull (R 0 w)) = ⊥
    rw [z,G.hull_bot]
    exact (e.comp G.inc).app_bot
  intro x b A n tier live pos
  obtain ⟨balance,mint⟩ := use tier live pos
  constructor
  · intro ε hε
    filter_upwards [balance _ (half_pos hε),
      (low age tier live pos).eventually (gt_mem_nhds (half_pos hε))] with i h₁ h₂
    change rk (e _) ≤ _ at h₁
    rw [e.rk_app] at h₁
    have gain := (div_lt_iff₀ (t.unit_pos B.gears (glyph d A i))).mp h₂
    change rk ((e.comp G.inc) (G.hull (R b (glyph d A i)))) ≤ _
    rw [(e.comp G.inc).rk_app]
    unfold tax at gain
    linarith only [gain,h₁]
  · intro a
    refine ⟨(mint a).1.mono ?_,(mint a).2⟩
    intro i hi
    exact hi.trans (e.app_le_app.mpr (G.contained _))

end Galaxy

end OAI.NumberTheory.Langlands.LatticeModifications
