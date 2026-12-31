module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Lagoon.Keeps
public import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Yield
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Gear

/-!
# Vacuum on a sibling deck
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve


open Supply Vacuum Dust Filter
open scoped Topology

section
variable {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]

structure Scheme.Primed (S : Scheme) (D : Deck U) (t : Tempo U) (F : Face)
    (r : I → RateCard) (c : ∀ i, Cost (N i))
    (w : ∀ i, Weave (N i) Badge)
    (vol : (Col → ℝ) → ℝ) : Prop where
  choir : S.Choir D t
  unlit : ∃ q ∈ D, S.lit q.name = false
  nonempty : F.Nonempty
  sub : F ⊆ S.shape
  continuous : Continuous vol
  stock : ∀ᶠ i in U.f, Stock (D.tray i).badges (c i) (w i) ∧ (w i).Flat (D.tray i).badges
  traces : ∃ (w₀ : ∀ i, Weave (N i) Badge) (V : Album) (θ : I → V.Θ) (T₀ T : Tune),
    (∀ᶠ i in U.f,
      Lagoon.Keeps (fun A => A ⊆ (D.tray i).badges ∧ ¬ S.Color A) (w i) (w₀ i) ∧
      Stock (D.tray i).badges (c i) (w₀ i) ∧ (w₀ i).Flat (D.tray i).badges) ∧
    (∀ x, 0 ≤ x → F.supports x → V.total F x = vol x) ∧
    Tendsto θ U.f (𝓝 V.center) ∧
    ∀ᶠ i in U.f,
      Oracle (D.epoch.inn i) ((D.tray i).shelf F) T₀ r c w₀ (V.vol (θ i)) ∧
      Soot.Yield (D.epoch.inn i) ((D.tray i).shelf F) T r c w S.arity (V.vol (θ i))

end

class LagoonLaw : Prop where
  positive {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
    {S : Scheme} {D : Deck U} {t : Tempo U} {F : Face}
    {r : I → RateCard} {c : ∀ i, Cost (N i)}
    {w : ∀ i, Weave (N i) Badge}
    {vol : (Col → ℝ) → ℝ} :
    S.Primed D t F r c w vol →
    Positive U D.kit F (fun i => (r i).scale)
      (fun i => S.book (t.design.seq i) (w i)) c vol

end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
