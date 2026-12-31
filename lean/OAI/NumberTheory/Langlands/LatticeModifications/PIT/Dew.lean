module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Calm
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Issue
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterBasic

/-!
# Pollination criterion

Pulses issued into positive widths, with an extra era credential
(dew). For widths shrinking to zero, obtain edict motion
authorization after diagonalizing. A booster requests such
pulses in bulk.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Topology Supply

variable {I : Type} {M : Machine I} {D ι : Type}

abbrev Dew (M : Machine I) := (m : I → Marker) → (Y : I → Tokens) → Pulse M Y → Prop

structure Bud (s : Station I) (x : Qty) (Y : I → Tokens) (m : I → Marker) : Prop where
  allowed : Allowed s.U s.K s.F Y
  width : HasWidth s.U s.F Y x
  white : s.F.White x
  marked : ∀ᶠ i in s.U.f, (s.K i).Marked (Y i) (m i) ∧ (m i).slots = s.F.slots

def patientDew (s : Station I) (v : Viewer M) : Dew M :=
  fun m _ g => Patient s v.lamp m (Pulse.coin g v)

def Pollinates [Zero D] (e : Edict M D ι) (P : Dew M) :=
  ∀ (x : ℕ → Qty) (Y : ℕ → I → Tokens) (m : ℕ → I → Marker)
    (g : ∀ n, Pulse M (Y n)),
  Tendsto x atTop (𝓝 0) →
  (∀ᶠ n in atTop, Bud e.st (x n) (Y n) (m n) ∧ P (m n) (Y n) (g n)) →
  Sluggish e.st.U (fun k =>
    let y := fun i => Y (k i) i
    let u : Pulse M y := fun i => g (k i) i
    ∀ fee, FreePulse e.st fee y →
      e.guard.OK e.st.U (Pulse.shot u) → e.toOrders.Pulses e.st.U fee u)

abbrev Issuer (M : Machine I) := ∀ i Y, M.Mask i → EntryCoin M i Y

def Issuer.pulse (f : Issuer M) (Y : I → Tokens) : Pulse M Y :=
  fun i => f i (Y i)

def Booster (s : Station I) (G : Guard M) (P : Dew M) :=
  ∀ r : Region M, BankZone s.U r →
    ∃ f : Issuer M, ∀ x Y m, Bud s x Y m →
      P m Y (f.pulse Y) ∧ G.OK s.U (Pulse.shot (f.pulse Y)) ∧
        (Pulse.shot (f.pulse Y)).Uses s.U r

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
