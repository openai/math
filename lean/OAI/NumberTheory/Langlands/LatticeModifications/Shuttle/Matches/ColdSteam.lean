module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Canon
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Steam

/-!
# Chill transfer through a probe leg
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open _root_.CategoryTheory DG

open scoped Ac

open Filter Topology Stem Db

variable {I : Type} {U : UFrame I} {A B : I → Heart}
variable [Db.Law]

variable [RoofLaw] [RangeLaw.{0}] [BUP.Law] [U.CI]
variable {ι : Type} {d : ι → ℕ}
variable {H N : (Probe.cat ℚ d (harbor U A).sea).Obj} {f : H ⟶ N}

/-- Transport chill through steamer legs. -/
lemma chill_leg {tips : Entries A → Prop}
    (st : Steams (harbor U B) f)
    (aux : ∀ x, 0 ≤ x →
      ∃ X, (harbor U A).Tickets X (N.ob (Probe.corner d x)) ∧ Chill B tips X)
    {V} (v : (harbor U A).Tickets V (H.ob (Probe.corner d 0))) :
    Chill B tips V := by
  intro T m s funds wet ε e
  obtain ⟨M,n,p⟩ := funds
  obtain ⟨S,δ,pos,k,h⟩ := st M n (ε/2) (half_pos e)
  choose X ticket cold using fun x : S => aux x.1 (pos x.1 x.2)
  filter_upwards [p, eventually_all.mpr
    (fun x => cold x _ _ _ ⟨M,n,p⟩ wet δ k)] with t a b
  obtain ⟨r,bound,cost⟩ := canon (s t) a.1 a.2
  have z := h r bound (fun x hx =>
    le_of_tendsto (cost (ticket ⟨x,hx⟩)) (b ⟨x,hx⟩))
  exact (cost v).eventually (ge_mem_nhds (z.trans_lt (half_lt_self e)))

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
