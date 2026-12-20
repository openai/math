module
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Palette
public import OAI.NumberTheory.EllipticRank.FQ.Plant

/-!
# Colored Plant predicate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.FQ.Plant

open Gems OAI.NumberTheory.RankCircuits NSA Growth HX Classical
set_option synthInstance.maxSize 4096

variable {z : Input} (P : Plant z) (p : z.P)
  {I : Type} (τ : z.loc ⟶ᵢ fixed I)

@[internal] def Admits [Fintype I] : Prop :=
  ★[F := z.f](∀ i, (∑ v ∈ (F.group p).filter (fun v => τ v = i), F.K.wt v) *
    Fintype.card I = 1)

structure Fits [Fintype I] (c : Palette P.H I) : Prop where
  dim {a} (U : P.C.Zone a) (i : I) :
    (c.pick {i} (P.red p U)).dim * Fintype.card I = (P.red p U).dim
  veil (s : Set I) {a} {x : z.Ore a} {r : z.Voices a}
    (h : z.Clear x r) (m : IPred z.loc)
    (e : ★[F := z.f](∀ v ∈ F.group p, m v ↔ τ v ∉ s)) :
    c.pick s (P.red p (P.ingot x)) = P.mute p x (z.blind r m)

def Colored : Prop :=
  ∀ p ∈ z.marks, ∀ {I : Type} [Fintype I] (τ : z.loc ⟶ᵢ fixed I),
    Admits p τ → ∃ c, P.Fits p τ c

end OAI.NumberTheory.EllipticRank.FQ.Plant
