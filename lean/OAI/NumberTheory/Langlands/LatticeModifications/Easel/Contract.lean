module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.Vacuum
public import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Yield

/-!
# Three-tone vacuum contract
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


open Vacuum Dust Filter
open scoped Topology

/-- Local stock, as in a ready box, also requiring flatness; no
slot separation needed here. -/
structure Installation {N : Ac.{0}} [Tensor N] (B : Badges) (c : Cost N)
    (w : Weave N Badge) : Prop where
  workshop : c.Workshop
  valid : w.Valid B
  flat : w.Flat B
  light : w.toMill.Light c.rank B

section

variable {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]

/-- Preparedness for literal endpoint decks. The two tunes needn't
be the same. The legacy weave is used only as a source of ordinary
estimates in the same ordinary book. -/
structure Scheme.Primed (S : Scheme) (D : Deck U) (t : Tempo U)
    (r : I → RateCard) (c : ∀ i, Cost (N i))
    (w : ∀ i, Weave (N i) Badge)
    (vol : (Col → ℝ) → ℝ) : Prop where
  choir : S.Choir D t
  continuous : Continuous vol
  stock : ∀ᶠ i in U.f, Installation (D.tray i).badges (c i) (w i)
  traces : ∃ (w₀ : ∀ i, Weave (N i) Badge) (V : Album) (θ : I → V.Θ) (T₀ T : Tune),
    (∀ᶠ i in U.f, (w₀ i).b = (w i).b) ∧
    (∀ x, 0 ≤ x → S.face.supports x → V.total S.face x = vol x) ∧
    Tendsto θ U.f (𝓝 V.center) ∧
    ∀ᶠ i in U.f,
      Oracle (D.epoch.inn i) ((D.tray i).shelf S.face) T₀ r c w₀ (V.vol (θ i)) ∧
      Soot.Yield (D.epoch.inn i) ((D.tray i).shelf S.face) T r c w S.arity (V.vol (θ i))

end

class PaintLaw : Prop where
  valid {N : Ac.{0}} [Tensor N] {S : Scheme} {d : Draft} {T : Tray} {w : Weave N Badge} :
    S.Legible d T → w.Valid T.badges →
    (S.book d w).Valid T.kit.tokens
  writes {N : Ac.{0}} [Tensor N] {S : Scheme} {d : Draft} {T : Tray} {w : Weave N Badge} :
    S.Legible d T → w.Valid T.badges → w.Flat T.badges →
    S.Writes d T w.b (S.book d w)
  positive {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
    {S : Scheme} {D E : Deck U} {t : Tempo U}
    {r : I → RateCard} {c : ∀ i, Cost (N i)}
    {w : ∀ i, Weave (N i) Badge}
    {vol : (Col → ℝ) → ℝ} :
    S.Primed D t r c w vol → E ⊆ D → S.Can E →
    Positive U E.kit S.face (fun i => S.scale (t.design.seq i) (r i))
      (fun i => S.book (t.design.seq i) (w i)) c vol

end OAI.NumberTheory.Langlands.LatticeModifications.Easel
