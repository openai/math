module

public import OAI.NumberTheory.Langlands.WireSys.JunctionOp
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry

/-!
From passive junctions and specialization squares, make active compatibility
with ordinary chart kernels and signed fingerprints.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Dust Supply Filter WireSys

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S}
  {I : Type} {W : WireSys B.N} {Y : I → WireSys B.N}

namespace Tailor

variable (s : g.Shop) (x : Tailor W) (v : x.a.View)
  (y : ∀ i, Tailor (Y i)) (w : ∀ i, (y i).a.View)

abbrev Tour := (x.actor s).Tour v (T := B.theme S Y) (fun i => (y i).actor s) w

variable (t : Tour s x v y w) (k : W.Junction Y)

/-- The active wind is a lift of the passive junction along
the specializations, and the reel on ordinary scripts uses this junction. -/
structure Cursor : Prop where
  reel : t.reel = Tender.reel S k
  tracks {X} {p : W.op.pred X} {q} (hp : k.op.rel p q) :
    t.wind.Tracks X ((x.special v).sp p)
      (fun i => ((y i).special (w i)).sp (q i))

end Tailor

namespace Tailor.Cursor

variable {s : g.Shop} {x : Tailor W} {v : x.a.View}
  {y : ∀ i, Tailor (Y i)} {w : ∀ i, (y i).a.View}
  {t : Tour s x v y w} {k : W.Junction Y}
  (h : Cursor s x v y w t k)
  (U : UFrame I) (hk : k.Valid U) (hw : t.wind.Valid U)
  (hx : x.Key s) (hy : ∀ᶠ i in U.f, (y i).Key s)
  {a : (B.script S W).Record} {b : (B.theme S Y).Records}
  (hab : t.Admits U a b)


private theorem tracks_congr (U : UFrame I) (hw : t.wind.Valid U)
    {X p q q'} (r : t.wind.Tracks X p q)
    (e : ∀ᶠ i in U.f, q i = q' i) : t.wind.Tracks X p q' :=
  hw.congr r (e.mono fun _ hi => congrArg _ (congrArg _ hi))

include h hk hab

private abbrev adjust (e : (B.script S W).Record) (d : (B.theme S Y).Records) :
    (B.theme S Y).Records :=
  fun i => { d i with tray := e.tray }

/-- The positive kernels on records cross in horizontal (passive)
orientation. This holds also out of bounds across the family:
the target records here use the fixed preparation of the source. -/
private theorem raw (A : Badges) (hA : A ⊆ a.tray.badges) :
    k.op.rel (g.raw W a A)
      (fun i => g.raw (Y i) (adjust a b i) A) := by
  have z := hab.runs
  rw [h.reel] at z
  unfold Foundry.raw
  apply hk.op.cyl
  apply Junction.op_rel.mpr
  exact z _ (Badges.withZoom_mono hA)

/-- Crossing signed fingerprints does not require extra assumptions:
ink is defined from raw kernels at the *passive* systems. -/
private theorem ink (c : Cell Badge) (hc : c.Fits a.tray.badges) :
    k.op.rel (g.ink W a c)
      (fun i => g.ink (Y i) (adjust a b i) c) := by
  unfold Foundry.ink Foundry.nulls
  apply hk.op.pre
  apply hk.op.finset_inf
  intro j _
  apply hk.op.pre
  apply hk.op.cyl
  exact raw h U hk hab _ (Finset.union_subset hc.sub
    (Finset.mem_powerset.mp (hc.grains j.mates.mem)))

include hw hx hy

theorem reads_signs :
    t.wind.Reads a b ∧ t.wind.Signs a b := by
  have ae : ∀ᶠ i in U.f, (adjust a b i).Sound := by
    filter_upwards [hab.reaches] with i hi
    simpa only [adjust, hi.2] using hi.1
  constructor
  · intro A hA
    have z := h.tracks (raw h U hk hab A hA)
    rw [← hx.ker v a A hab.sound hA] at z
    exact tracks_congr U hw z (by
      filter_upwards [ae, hy] with i hi yi
      exact (yi.ker (w i) _ A hi hA).symm)
  · intro c hc
    have z := h.tracks (ink h U hk hab c hc)
    rw [← hx.mark v a c hab.sound hc] at z
    exact tracks_congr U hw z (by
      filter_upwards [ae, hy] with i hi yi
      exact (yi.mark (w i) _ c hi hc).symm)

end Tailor.Cursor


end OAI.NumberTheory.Langlands.LatticeModifications
