module

public import OAI.NumberTheory.Langlands.PNT.Ideals
public import OAI.NumberTheory.Langlands.DegreeOne

/-!
# Sample sets of absolute degree-one places

P7 constituents, ss:sampling.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open _root_.Filter Topology

variable {F : Type} [Field F] [NumberField F]

open Classical in
/-- Missing mass of `S` in a log window. -/
noncomputable def missingMass (S : Set (FinPlace F)) (u R : ℝ) : ℝ :=
  (PNT.ideals F).mass
    (fun v => if v.q = v.p.val ∧ v ∉ S then (1 : ℝ) else 0)
    (Set.Icc (u - R) (u + R))

/-- Set of degree-one places dense in each fixed-width window along `u`. -/
structure SampleSet (S : Set (FinPlace F)) (u : ℕ → ℝ) : Prop where
  degree : ∀ v ∈ S, v.q = v.p.val
  tendsto : Tendsto u atTop atTop
  missing : ∀ R : ℝ, 0 < R → Tendsto (fun j => missingMass S (u j) R) atTop (𝓝 0)

end OAI.NumberTheory.Langlands
