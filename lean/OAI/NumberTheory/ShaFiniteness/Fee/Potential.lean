module
public import OAI.NumberTheory.ShaFiniteness.Fee.Flat
public import OAI.NumberTheory.ShaFiniteness.FS.Charge

/-!
# Fee potentials on boundaries of optimizer bins
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FS
open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

variable {D : Script} [TapeTheory] (S : FS D) (B : S.tape.Hist) (s : S.menu)
  (p : Fee.Probe D)

open Classical in
def clips : (S.slot s).Bases := fun u =>
  if Unram D.K u.1 then S.bases B s u else S.shrink s p u

theorem clips_fin : ∀ᶠ u in cofinite, S.clips B s p u = (S.slot s).base u := by
  filter_upwards [S.bases_fin B s, S.shrink_fin s p] with u hu hv
  simp only [clips,hu,hv,ite_self]

abbrev clipped (w : ℝ) : S.W.Bundle :=
  ((S.slot s).can w).modify (S.clips B s p) (S.clips_fin B s p)

def prong (X : S.tape.Cut) (w : ℝ) : ℝ :=
  (S.charged B s w).price (S.view s X) -
    (S.clipped B s p w).price (S.probe s p ⊓ S.view s X)

def pot (X : S.tape.Cut) : ℝ :=
  S.prong B s p X s.val.width -
    (1 - p.keep S.menu s.val) * s.val.nu * S.tape.deg B X

open Classical in
/-- At endpoints, increments of this potential fund bin fees. -/
def phi (f : Fee D) (X : S.tape.Cut) : ℝ :=
  if h : f.Valid S.menu then S.pot B ⟨_,h.mem⟩ f.p X else 0

theorem phi_eq_pot {f : Fee D} (h : f.Valid S.menu) (X) :
    S.phi B f X = S.pot B ⟨_,h.mem⟩ f.p X := dite_eq_left h

end OAI.NumberTheory.ShaFiniteness.FS
