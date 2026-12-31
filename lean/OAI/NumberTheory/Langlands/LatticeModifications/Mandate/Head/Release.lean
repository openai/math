module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Head.Loom
public import OAI.NumberTheory.Langlands.LatticeModifications.EaglePass
public import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Rate

/-!
# Lifts from clearance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}


namespace Head

variable {H : Head P}

lemma Permit.clearance {m : Brocade H.shape}
    {G : Face} {w : G → ℚ} {r u} (a : H.Permit w m.aperture r u) :
    m.Clearance (H.dial G) u w r :=
  ⟨a.pos,⟨a.pos.le,a.backs⟩,a.bounds⟩

open Clearance

variable (H) in
/-- The clearance agent's quote for a stage (indexed by any stage with
our quake shape) ensures our lifts for an entire loaded face. -/
lemma release (hp : P.Good) {s : Stage l} (hs : P.s.q.shape = s.q)
    {D : Domain S.clock} (d : D.Good)
    {κ r} (R : Rate D s Regalia.kronecker κ r)
    {G : Face} (hg : G ⊆ P.F) (ne : G.Nonempty)
    (hc : ∀ i ∈ G, P.t.colors i ∈ D.K)
    {w : G → ℚ} (h : Load S.clock D.σ (fun i : G => P.t.colors i.val) w) :
    H.Covers w κ r := by
  obtain ⟨i,hi⟩ := ne
  exact H.cover hp hs R.pos (R.pay d hp hs hg hc ⟨i,hi⟩ h)

end Head
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
