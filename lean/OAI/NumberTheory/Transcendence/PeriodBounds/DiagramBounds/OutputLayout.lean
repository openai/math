module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.UniformPreparation
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Recentering
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricUnits

/-!
# Returning to the output layout

Adjoining the ancillas (including modes) on the full AuxiliaryCompletion of a Season.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.RecoveryOrders

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Presentation Filter
open scoped Alphabet Topology

lemma mac (F : ThermalInput) (n : ℕ) : uMac F.k n = F.unit n * √(Real.log F.k) := by
  rw [uMac, signal, ThermalInput.unit]; ring

variable [OperatorBounds] [Stabilize.{1,1}] [Digit]
  {A : Arena} {G : Glow A} {F : ThermalInput} {S : Mask (Safe F.C.mood)}
  (r : RecoveryOrders G F S)
  {Y : Type} [Alphabet Y] {P : SeedTable} (d : SeedPreparation P Y)

abbrev hall (n : ℕ) := AuxiliaryCompletion F.C S (r.table n (Y × d.W) d.pile)

def adorn (n : ℕ) (x : AuxiliaryCompletion F.C S (F.page n Y)) : r.hall d n :=
  run (F.zipG n Y d.W) (x ⊠ (r.dress n d.anc).val) ⊠ r.restful n d.pile

@[simp] lemma dist_adorn (n : ℕ) (x y : AuxiliaryCompletion F.C S (F.page n Y)) :
    dist (r.adorn d n x) (r.adorn d n y) = dist x y := by
  rw [adorn, adorn, dist_pack_right, dist_run, dist_pack_right]

lemma isometry_adorn (n : ℕ) : Isometry (r.adorn d n) :=
  Isometry.of_dist_eq (r.dist_adorn d n)

variable [AddCommGroup Y]

/-- Cast and adorn a recentered specialized state. -/
def target (J : ℝ) (c : r.Cast) (x : A Y) : r.hall d c.n :=
  r.adorn d c.n (c.act (thaw G J x)).val

/-- The reference, also represented by a constant SeedTree. -/
def score (J t : ℝ) (n : ℕ) (q : Probe Y) : r.hall d n :=
  r.adorn d n (r.dress n (q.topper J t)).val

variable {r} [∀ X, WSpace (Dome F.C S X)]

lemma Hot.reference (h : r.Hot) (g : r.Acts P) (J t : ℝ) (n : ℕ) (q : Probe Y) :
    r.serve g (d.ref q J t) n = r.score d J t n q := by
  rw [SeedPreparation.ref, h.serve_known, dress]
  rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.RecoveryOrders
