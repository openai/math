module

public import OAI.NumberTheory.Langlands.Remit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTProgram.InjectBound.Inject

/-!
# Receipt criterion for program output
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WTProgram

open Topology.Langlands
open AG AG.Space Ordnance Lab

variable {R : Roster} {S : Shape R}
    [ChowBM R.k] [Biv (Space R.k)]
    [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [WTProgram R]

def Honors (A : Ordnance S) {σ : Type} [Finite σ] (d : Dial S σ)
    (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ) {r}
    (x : Op (bounded R.p R.k R.σ (S.profile i).word r).toPt)
    (w : A.Offer σ) : Prop :=
  w.Valid (A.alcove d) ∧ ∀ μ, (A.alcove d).Trusted μ →
    ∃ f, w.Receipt μ f ∧
      ∀ z, run A d i j e μ (MarkCH.inject A.D.wtRep x z) = f z

variable {A : Ordnance S} {σ : Type} [Finite σ] {d : Dial S σ}
    {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ} {r : ℕ}
    {x : Op (bounded R.p R.k R.σ (S.profile i).word r).toPt}
    {w : A.Offer σ} {μ : (A.alcove d).Stamp}

open Plaques

lemma Honors.fixed [R.Valid] (h : Honors A d i j e x w) (t : (A.alcove d).Trusted μ)
    {K} (co : IsCO K) (le : w.U ≤ K)
    (fixed : ∀ j' ∈ K, ∀ z,
      MarkCH.inject A.D.wtRep x (A.D.plaques.rep j' z) =
        MarkCH.inject A.D.wtRep x z)
    {c} (wc : A.D.plaques.Coin w.U w.O c) (kc : A.D.plaques.Coin w.U K c) :
    run A d i j e μ (MarkCH.inject A.D.wtRep x
      (A.D.plaques.chip (flood_small co.isCompact kc.small))) =
      R.Haar.real K * w.pay μ c := by
  obtain ⟨f,r,hf⟩ := h.2 μ t
  have e : flood w.U c = c :=
    Set.Subset.antisymm (wc.fixed.flood_sub Set.Subset.rfl) (subset_flood _ _)
  rw [hf,r.fixed h.1.co co le ⟨le_rfl, wc⟩ kc _,e]
  intro j' hj
  rw [← hf, ← hf, fixed _ hj]

end WTProgram
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
