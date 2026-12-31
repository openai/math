module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastVenue

/-!
# Coin press and recoil

Switch proposal: can a fee be stamped? Need switches for
all words at that fee (column from vacuum) with the trial badge,
by a single annual procedure. Pairing criterion for rank switches
and recoil: a simultaneous partner chosen by displacement
can stamp both fees.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]

/-- Marker requirement on word inventory. -/
def Inked (s : Station I) (m : I → Marker) (Y : I → Tokens) :=
  ∀ᶠ i in s.U.f, (s.K i).Marked (Y i) (m i) ∧ (m i).For s.F ∧ s.Gate (m i)

namespace Edict

variable (e : Edict M D ι)

/-- Stamping proposals at a fixed fee, avoiding a reserve. The
selector form allows stamping the terms of varying packets. -/
def Emboss (m : I → Marker) (r : Region M) (w : Entry I D) :=
  ∃ f : ∀ i Y, M.Mask i → EntryCoin M i Y,
    ∀ Y, e.TermOK ⟨Y,w⟩ → Inked e.st m Y →
      ∀ g : Pulse M Y, (∀ᶠ i in e.st.U.f, g i = f i (Y i)) →
        e.Switch w g ∧ (Pulse.shot g).Uses e.st.U (fun i => (r i)ᶜ)

/-- Pairing criterion by a trial mate. -/
def Partners (flat : Prop) :=
  ∀ A, Usage e.st.U e.st.K e.st.F e.roles A →
  ∀ r : Region M, ThinZone e.st.U r →
  ∀ (t u : Entry I D), Approaches e.st.U e.st.F t.year t.width →
    Approaches e.st.U e.st.F u.year u.width →
    e.head.lab t = e.head.lab u →
      ∃ x : TestCase M D, x.Ready e.st e.roles ∧ x.ctx.Use e.st A ∧
        e.Even flat (x.caster.tag + t) ∧
        e.Emboss x.stamp.mark r (x.caster.tag + t) ∧
        e.Emboss x.stamp.mark r (x.caster.tag + u)

/-- Coin supply for zero fees. -/
def Coiner :=
  ∀ r : Region M, ThinZone e.st.U r →
    ∀ m w, w.WhiteBlank → e.Emboss m r w

end Edict

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
