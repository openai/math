module

public import OAI.NumberTheory.Langlands.LatticeModifications.Film.Codec
public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleDispatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Register.Valid.ReadDegree

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Scene.Passbook
open _root_.Filter Topology Lab Euler
open scoped CoeffNorm

open Film

variable {σ : Type} [Finite σ] {L : Lab σ} {A : Scene L} {d : Direction L}
    {m : Seal.Mode} {D : ℕ} {P : A.Passbook d}

/-- Lift a bare object to representatives in the paid till. -/
def Pull (P : A.Passbook d) (m : Seal.Mode) (Y : (A.sec m).C.Obj) (X) :=
  ∃ F, A.Ticket m P.till.home d.old P.seed 1 F ∧ VenueHelp.Ships _ _ _ X (F.h.obj Y)

/-- Horizontal polynomial for bare objects. -/
def film (P : A.Passbook d) (m : Seal.Mode) (D : ℕ) (Y : (A.sec m).C.Obj) (s) :=
  spool D (fun l => P.issue m (d.scaleGloss l s) Y)

structure Booth (P : A.Passbook d) (m : Seal.Mode) (D : ℕ) : Prop extends P.Valid m D where
  ready : A.Ready
  staffed : (A.sec m).Staffed
  soldAt : A.SoldAt m P.till.home d.old P.seed 1

namespace Booth

variable [BookLaw] (h : P.Booth m D)
include h

omit [Finite σ] in
theorem pull (Y) : ∃ X, P.Pull m Y X := by
  obtain ⟨F,f⟩ := h.soldAt
  obtain ⟨X,r⟩ := VenueHelp.ships h.toValid.license (F.h.obj Y)
  exact ⟨X,F,f,r⟩

variable {Y : (A.sec m).C.Obj} {X : ℕ → P.till.home.C.Obj} {s : d.desk.Script}

omit [Finite σ] in
lemma fare (r : P.Pull m Y X) {z} (hz : z ∈ L.ctube) :
    Tendsto (fun i => P.till.home.P.fare (d.old z) (X i)) UFrame.omega.f
      (𝓝 ((A.sec m).P.fare z Y)) := by
  obtain ⟨F,f,e⟩ := r
  exact h.toValid.fare_limit f e h.staffed hz

omit [BookLaw] in
lemma watch_le (e : d.Eligible s) (x) :
    (watch d.old (P.till.register.read s x)).totalDegree ≤ D :=
  (watch_degree ..).trans (h.valid.register.degree_read e.sound _)

variable [SealLaw]

lemma watch_rune (r : P.Pull m Y X) (e : d.Eligible s) (l) :
    Tendsto (fun i => runeAt 0 l (watch d.old (P.till.register.read s (X i)))) UFrame.omega.f
      (𝓝 (P.issue m (d.scaleGloss l s) Y)) := by
  obtain ⟨F,f,k⟩ := r
  simp_rw [runeAt_watch,map_zero]
  exact h.toValid.scaleGloss_limit f k h.ready e l

theorem collapse (r : P.Pull m Y X) (e : d.Eligible s) :
    Tendsto (fun i => watch d.old (P.till.register.read s (X i))) UFrame.omega.f
      (𝓝 (P.film m D Y s)) :=
  tendsto_spool (.of_forall fun _ => h.watch_le e _) (h.watch_rune r e)

lemma rune_film (Y) (e : d.Eligible s) (l) :
    runeAt 0 l (P.film m D Y s) = P.issue m (d.scaleGloss l s) Y := by
  obtain ⟨X,r⟩ := h.pull Y
  exact rune_spool (.of_forall fun _ => h.watch_le e _) (h.watch_rune r e) _

end Booth
end Scene.Passbook
end OAI.NumberTheory.Langlands.LatticeModifications
