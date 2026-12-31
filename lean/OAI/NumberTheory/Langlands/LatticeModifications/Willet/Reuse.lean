module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pad.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.Scenery

/-!
# Ordinary tests which can still be used after specialization

Here we only need the following syntactic effect of a step: years pull back
and the inventory may grow. We keep even loose ordinary tests together with
their strict bumps. One use: accessing specialization on assays which actually
price a record of vanishing, with its calibration by equations in year units.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Willet

open Filter Supply PIT

set_option autoImplicit false

variable {I J : Type} {S : Theme I} {T : Theme J}

/-- One-way permission to keep using old ordinary words. -/
structure Reuse (U : UFrame I) (V : UFrame J) (g : J → I)
    (x : S.Records) (y : T.Records) : Prop where
  tendsto : Tendsto g V.f U.f
  trays : ∀ᶠ j in V.f, (x (g j)).tray ⊆ (y j).tray
  names : ∀ᶠ j in V.f, (y j).tray.Names

namespace Reuse

variable {U : UFrame I} {V : UFrame J} {g : J → I} {x : S.Records} {y : T.Records}
  {F : Face} {A D : I → Tokens} {m : I → Marker} {z : Qty}
  (r : Reuse U V g x y)

include r

lemma kit : ∀ᶠ j in V.f, x.kit (g j) ≤ y.kit j := by
  filter_upwards [r.trays, r.names] with j h n
  exact Tray.kit_mono n h

lemma allowed (a : Allowed U x.kit F A) : Allowed V y.kit F (A ∘ g) where
  valid := by
    filter_upwards [r.tendsto.eventually a.valid, r.kit] with j h k
    exact h.trans k.1
  fits := r.tendsto.eventually a.fits

private lemma buffer {p : Addr → ℕ} (a : Buffered U p A) : Buffered V p (A ∘ g) := by
  obtain ⟨f, h, k⟩ := a
  exact ⟨f, h, r.tendsto.eventually k⟩

lemma usage {w : Roles I} (a : Usage U x.kit F w A) : Usage V y.kit F (w ∘ g) (A ∘ g) where
  toAllowed := r.allowed a.toAllowed
  regular := r.tendsto.eventually a.regular
  roles := r.tendsto.eventually a.roles
  spare := ⟨r.buffer a.spare.batchSpare, r.buffer a.spare.roleSpare⟩

lemma width (a : HasWidth U F A z) : HasWidth V F (A ∘ g) z where
  supports := a.supports
  current := r.tendsto.eventually a.current
  le := r.tendsto.eventually a.le
  tendsto := a.tendsto.comp r.tendsto

private lemma marked (a : Allowed U x.kit F A)
    (b : ∀ᶠ i in U.f, (x.kit i).Marked (A i) (m i) ∧ (m i).slots = F.slots) :
    ∀ᶠ j in V.f, (y.kit j).Marked (A (g j)) (m (g j)) ∧ (m (g j)).slots = F.slots := by
  filter_upwards [r.kit, r.tendsto.eventually (a.valid.and b)] with j k h
  exact ⟨(Kit.marked_iff k h.1).mp h.2.1, h.2.2⟩

lemma broad (a : Pad.Broad (x.station U F) z A m) :
    Pad.Broad (y.station V F) z (A ∘ g) (m ∘ g) where
  white := a.white
  current := r.tendsto.eventually a.current
  nonneg := r.tendsto.eventually a.nonneg
  tendsto := a.tendsto.comp r.tendsto
  allowed := r.allowed a.allowed
  spare := r.buffer a.spare
  marked := r.marked a.allowed a.marked
  gate := r.tendsto.eventually a.gate
  plain := r.tendsto.eventually a.plain

lemma ordMark (a : OrdMark (x.station U F) z A m) :
    OrdMark (y.station V F) z (A ∘ g) (m ∘ g) where
  white := a.white
  width := {
    supports := a.width.supports
    current := r.tendsto.eventually a.width.current
    le := r.tendsto.eventually a.width.le
    upper c ε h := r.tendsto.eventually (a.width.upper c ε h)
  }
  allowed := r.allowed a.allowed
  marked := r.marked a.allowed a.marked
  gate := r.tendsto.eventually a.gate
  trim := r.buffer a.trim
  plain := r.tendsto.eventually a.plain

lemma frame (a : Pad.Frame (x.station U F) z A D m) :
    Pad.Frame (y.station V F) z (A ∘ g) (D ∘ g) (m ∘ g) where
  toBroad := r.broad a.toBroad
  strict := r.ordMark a.strict
  tender :=
    ⟨r.allowed a.tender.allowed, r.buffer a.tender.spare, r.width a.tender.width⟩
  fits := by
    refine ⟨r.tendsto.eventually a.fits.disj, ?_⟩
    change ∀ᶠ j in V.f, (y.kit j).Before (D (g j)) (m (g j)).word
    filter_upwards [r.kit, r.tendsto.eventually a.tender.allowed.valid,
      r.tendsto.eventually a.allowed.valid, r.tendsto.eventually a.marked,
      r.tendsto.eventually a.fits.before] with j k d v h b
    exact (Kit.before_iff k d (h.1.subset.trans v)).mp b
  paid := r.tendsto.eventually a.paid

end Reuse
end OAI.NumberTheory.Langlands.LatticeModifications.Willet
