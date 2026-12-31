module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.HandLaw.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lease
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Viewport
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StoneRise
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Verify
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastAssay

/-!
# Keystone clearance with glass pilot

In case of full windows on the Grade 0 film, the underlying
viewer already gives clearance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply

variable {I : Type} {M : Machine I} [Serre.Available.{0}]

theorem Keystone.glass {D ι : Type} [AddCommGroup D] [BidLaw]
    {e : Edict M D ι} {o : Office M D}
    (K : Keystone e o) (l : o.Laws e)
    (g : o.ClearGlass) (f : ∀ {p}, Valuable e.st e.head p → o.FullWindow e.st p) :
    Kept e (fun r => r = o.toViewer.reader e.st.U) := by
  obtain ⟨p⟩ := K.rill
  have z := K.aboard.pad
  have k := K.basic.heading
  refine Rill.Buoyant.kept_via (p:=p) (K.buoyant p) K ⟨l.verified_glass z k g f, ?_⟩
  intro _ c _ v h b
  exact Office.cast_from_screen l z k h
    (((o.glassMonitor e.st g (fun d => l.rules (Lit.valuable z k d))
          (fun d => f (Lit.valuable z k d))).solved
      (h.visit v l.valid.toAdmits)).mp b)

namespace Bare

variable {s : Station I} {v : Viewer M}

omit [Serre.Available.{0}] in
theorem Dock.clearGlass (h : Dock s v.lamp) : v.ClearGlass :=
  ⟨h.depth,h.factor⟩

theorem Ready.fullWindow (h : Ready s v) {q}
    (u : Valuable s (bareHead s.F) q) :
    (bareOffice s.F v).FullWindow s q where
  hi := top_unique (le_trans (Fuse.cut_top ..).ge
    ((subtle_iff_air ..).mp (h.room _ u).1.2))
  lo := bot_unique (le_trans ((subtle_iff_air ..).mp (h.room _ u).2.1)
    (Fuse.cut_bot ..).le)

theorem glass_kept [BidLaw] [Hand] {w : Wharf M} (h : Dock w.st v.lamp)
    (K : Keystone (bare w v) (bareOffice w.st.F v))
    (l : (bareOffice w.st.F v).Laws (bare w v)) :
    Kept (bare w v) (fun r => r = v.reader w.st.U) :=
  K.glass l h.clearGlass (fun b => (Hand.ready h).fullWindow b)

end Bare

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
