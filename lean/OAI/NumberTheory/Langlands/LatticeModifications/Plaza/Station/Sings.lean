module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Reads.Read

/-!
# Stationary sampling suffices
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open DG
open scoped Ac
open ArithmeticIntersections Arith Supply Solo Pair Pair.Illum Exchange Exchange.Borealis

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
variable [Reamp.{0}] [Serre.Available.{0}] {I : Type}
variable [Db.Law]
variable [VelocityKit.{0}]

open Exchange.Glacier

namespace Station

variable {U : UFrame I} {H : Station W U}

open Filter Set _root_.Topology

/-- Dense stationary samples suffice for the reading condition at a station. -/
theorem reads_of_loyal {D : Daylight S} {r : Wall.Reservoir}
    {p : H.Pulse} {c : Seal.Mode} {e : H.spool}
    {y : H.Y c e} {ψ : y.hall.cat → ℂ}
    {a : ℝ} {Ω : Anchor.Plaque S} {L : Offset S.n k → ℂ}
    (cont : ContinuousOn L (closure (Ω : Set (Offset S.n k))))
    {A} (ha : closure A = closure (Ω : Set (Offset S.n k)))
    (sample : ∀ g ∈ A,
      ∃ q, H.Clear D r false q ∧ p.v.ShiftsTo q.v g⁻¹ ∧
        ∃ v, Loyal (H.P.seat.lights q.o I) U H.G H.a H.recd c y.O.root H.m ψ v ∧
          L g = ((a * H.m.factorial : ℝ) : ℂ) * v) :
    H.Reads D r p y ψ a Ω L := by
  refine ⟨cont, ?_⟩
  rw [← ha] at cont ⊢
  intro g hg V hV ε hε
  obtain ⟨V, sub, op, mem⟩ := mem_nhds_iff.mp hV
  have hf : Tendsto (fun h => (h, L h)) (𝓝[A] g) (𝓝 (g, L g)) :=
    (continuousWithinAt_id.prodMk ((cont g hg).mono subset_closure))
  have : (𝓝[A] g).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hg
  obtain ⟨h, inV, hA⟩ := ((hf.eventually (op.mem_nhds mem)).and
    (eventually_mem_nhdsWithin (a := g) (s := A))).exists
  obtain ⟨q, clear, shift, v, loy, hv⟩ := sample h hA
  let f (v : ℂ) := (h, ((a * H.m.factorial : ℝ) : ℂ) * v)
  have hf : Continuous f := continuous_const.prodMk (continuous_const.mul continuous_id)
  have hv' : f v ∈ V := by
    dsimp only [f]
    rw [← hv]
    exact inV
  obtain ⟨v', mem', beat⟩ := loy.exists_beat hε (hf.continuousAt (op.mem_nhds hv'))
  exact ⟨h, q, clear, shift, v', beat, sub mem'⟩

end Station
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
