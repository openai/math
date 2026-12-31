module

public import OAI.NumberTheory.Langlands.LatticeModifications.EagleBerth
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Ceremony

/-!
# Agreements

Two invoices at the summit, with given budget, clearance on first
width, and discrepancy. At this point **no** palette or monic data
need to be fixed. For *any* chamber there will eventually be ceremony.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Summit

open Wall Supply Peak Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {t : EaglePath s} {Ω : Set (Offset S.n K)} (σ : Summit t Ω)
  {F G J : Face}
  (hx : G → ℚ)
  (C : Crate t G) (D : Crate t J)
  (p₁ : Invoice C.Q.dir) (p₂ : Invoice D.Q.dir)
  (B : Budget) (δ : ℝ)

def Ties : Prop :=
  C.Packed → D.Packed →
  ∀ {F : Face} {f : Feather s F} {hy : J → ℚ} {c μ},
    f.Fit t.rent hx hy c μ → f.Shows C → f.Shows D →
    ∀ᶠ i in σ.F.bunker.skyfilter, ∀ (u : σ.Deck false C.Y i) (v : σ.Deck true D.Y i),
      Ceremony (σ.saddle f (Feather.overhead F hx hy c) C D u v)
        hx hy S.clock.totalDim c μ B δ p₁ p₂

variable {σ hx C D p₁ p₂ B δ}

lemma Ties.wed (h : σ.Ties hx C D p₁ p₂ B δ)
    (hc : C.Packed) (hd : D.Packed)
    {f : Feather s F} {hy : J → ℚ} {c μ}
    (fit : f.Fit t.rent hx hy c μ) (fc : f.Shows C) (fd : f.Shows D) :
    ∃ i, ∃ (u : σ.Deck false C.Y i) (v : σ.Deck true D.Y i),
      Ceremony (σ.saddle f (Feather.overhead F hx hy c) C D u v)
        hx hy S.clock.totalDim c μ B δ p₁ p₂ := by
  have := ((h hc hd fit fc fd).and (σ.eventually_dock (σ.readmit false C.Y))).and
    (σ.eventually_dock (σ.readmit true D.Y))
  obtain ⟨i, ⟨e, ⟨u⟩⟩, ⟨v⟩⟩ := @Eventually.exists _ _ _ σ.solid.policy.neBot this
  exact ⟨_, _, _, e u v⟩

/-- Empty invoices also get the monic budget, with no requirements on B. -/
def Generous (σ : Summit t Ω) :=
  ∀ {G J : Face} (hx : G → ℚ) (C : Crate t G) (D : Crate t J) (B : Budget) {δ : ℝ},
    0 ≤ δ → σ.Ties hx C D (.empty _) (.empty _) B δ

end OAI.NumberTheory.Langlands.LatticeModifications.Summit
