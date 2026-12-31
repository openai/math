module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Cab.Pod
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Staff
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Jubilee

/-!
# Duet: job postings at a jubilee
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}


open PIT Peak

variable {I : Type} {M : Machine I}

namespace Jubilee

variable (j : Jubilee P) (r : Cab M P) (a : Staff M)

/-- Wing pods. -/
abbrev port := r.pod j.H false j.X a.x j.L.hx
abbrev starboard := r.pod j.H true j.Y a.y j.L.hy
abbrev duo : Duo (j.port r a) (j.starboard r a) (j.arena r a.z) := ⟨j.saddle,j.L.C⟩

abbrev portCaller := r.caller j.H false j.X a.x j.L.hx
abbrev starboardCaller := r.caller j.H true j.Y a.y j.L.hy

variable {j r a}

lemma fits (t : j.Route) (hp : P.Good) (hw : j.L.Good)
    {μ} (f : j.L.Full μ) (h : a.Valid r.U) : (j.duo r a).Fits :=
  ⟨t.aligned hp hw f,h.wharf_x,h.wharf_y⟩

end Jubilee
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
