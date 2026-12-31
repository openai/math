module

public import OAI.NumberTheory.Langlands.LatticeModifications.Domestic
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Hall
import OAI.NumberTheory.Langlands.LatticeModifications.At

/-! # Pinning arrows on a licence -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG

namespace Licence

/-- Prices support summit operations; and arrows from C are determined
by the assignment on g and the price convention on the target.
In particular the target can be another pinned category priced along
some matching of each upper-half-plane price of the source with an
upper-half-plane price of the target. A positive scale factor in
pricing is allowed (`Shows`); uniqueness doesn't even require pinning
that factor. -/
structure Pinned {ι : Type} {G : Graph} (m : Seal.Mode) (C : DGCat.{0}) [Stable C]
    (p : (ι → ℂ) → Price C.triCat) (g : G.Rep C.Obj) : Prop where
  complete ⦃z⦄ : z ∈ Probe.upper → m.Complete (p z)
  unique {D : DGCat.{0}} [Stable D] {q : (ι → ℂ) → Price D.triCat}
    {r s} {u v : C ⟶ D}
    (h : ∀ ⦃z⦄, z ∈ Probe.upper → m.Complete (q z))
    (f : ∀ ⦃z⦄, z ∈ Probe.upper → u.Shows (p z) (q z) r)
    (f' : ∀ ⦃z⦄, z ∈ Probe.upper → v.Shows (p z) (q z) s)
    (a : Nonempty (g.post u.h ≅ g.post v.h)) : u = v

end Licence


namespace Emission.Years.Age
open Licence Supply Filter

variable {I : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {T : Theme I}
variable {x : Years K T} {U : UFrame I} {p : x.Buttons}
  {s : ℕ → ℕ} {d : Deck U} {F : Face} {m : T.Records}
variable (a : x.Age U p s d F m)
include a

theorem pin [ZenithLaw] [CastLaw] [CanvasLaw] (c : Seal.Mode) :
    let V := x.venue U c F m
    Pinned c V.C V.P.price ((x.scene U F m).gen c) := by
  have r : (x.scene U F m).Ready := (ZenithLaw.polished a).toProduction.valid.ready
  exact ⟨fun _ => r.complete c,
    fun h f f' i => r.unique h ⟨i,f⟩ ⟨⟨Iso.refl _⟩,f'⟩⟩

theorem pin_wire [HallLaw] [SealLaw] (w : ∀ᶠ i in U.f, (x i).Wide) (c : Seal.Mode) :
    let V := x.venue U c F m
    Pinned c V.C V.P.price ((x.screen U F m).key c) := by
  have r := HallLaw.dense ⟨d,a⟩ w c
  refine ⟨fun _ => r.ready.complete c, ?_⟩
  intro D _ q _ _ _ _ h f f' i
  let V : F.cone.Venue := { C := D, P := ⟨q,fun _ => 0⟩ }
  exact Screen.Detects.unique r.detects (V := V) h f f' i.some

end Emission.Years.Age
end OAI.NumberTheory.Langlands.LatticeModifications
