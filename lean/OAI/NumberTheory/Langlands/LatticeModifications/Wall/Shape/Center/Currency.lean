module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Radium
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Spoils
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chronicle.Trade

/-! # From Radium to an all-in-one bare pricing package -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open AG Space

variable {R : Roster} {S : Shape R}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [ChernAPI R.k]
  [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [MarkerOrientation R.p R.k R.n R.E]
  [ChartChow R.k] [ReelBase R] [ReelLegend R]
  {c : S.Center} {ℓ : ℕ}

/-- Radium brings with it a chronicle of latches with matching form
and any positive clip-index in the domain of clips. -/
abbrev Radium.chronicle (r : c.Radium ℓ) : c.Chronicle where
  form := r.P.form r.B
  aperture := 1/4
  Listed := Trait.Clips
  latch := r.latch

lemma Radium.blue [LandAPI S] (r : c.Radium ℓ)
    (stocks : ∀ (A : Ordnance S) n (h : A.T.Clips n), A.Body → A.D.Portrait →
      A.N = .exactOnly S → (r.latch A.T n h).Stocked A) :
    r.chronicle.Blue := by
  have pos : 0 < r.chronicle.aperture := show (0:ℝ) < 1/4 from by norm_num
  refine ⟨pos, ?_⟩
  intro A n h std port e
  exact r.chronicle.trade e std pos h (r.bank ..) (stocks A n h e.body port std)

variable (S)

/-- Uniform in Radium and latch family. -/
theorem treasure_of_glimmer [LandAPI S] [Spoils S] (h : S.RankOne)
    (selectors :
      ∀ {c : S.Center} (A : Ordnance S) {n} (L : c.Latch A.T n), L.Glimmer →
        A.Body → A.D.Portrait → A.N = .exactOnly S → L.Stocked A) :
    ∃ ℓ₀ : ℕ, ∀ {c : S.Center} {ℓ}, ℓ₀ ≤ ℓ → ∀ r : c.Radium ℓ, r.chronicle.Treasure := by
  obtain ⟨ℓ₀, high⟩ := Spoils.win h
  use ℓ₀
  intro c ℓ tall r
  have blue : r.chronicle.Blue := r.blue (fun A _ _ => selectors A _ (r.glimmer ..))
  refine high r.chronicle r.P r.B blue rfl ?_
  intro T n p
  exact ⟨p, tall.trans (r.height ..), r.gilt ..⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
