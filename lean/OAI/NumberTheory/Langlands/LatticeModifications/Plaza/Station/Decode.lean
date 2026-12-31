module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Reader

/-!
# License the two tests separately

Supplement to the reading condition, in case the user
activates translated pulses separately for separate tests.
And also let them read at a *single* high order per
sample with true intercept (still need samples to arbitrarily high orders).

How to get around having to synchronize?
Low-test charge will be bounded by its scale,
uniformly over activated pulses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza

set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo Pair Pair.Illum Exchange Exchange.Borealis

open DG
open scoped Ac

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}
variable [Reamp.{0}] [Serre.Available.{0}] {I : Type}
variable [VelocityKit.{0}]
variable [Db.Law]

namespace Station

variable {U : UFrame I} (H : Station W U)

open Filter _root_.Topology Set

variable (D : Daylight S) (r : Wall.Reservoir)
  (p : H.Pulse) {c : Seal.Mode} {e : H.spool} (y : H.Y c e) (ψ : y.hall.cat → ℂ)

/-- Whole-system baseline (reading with zero requirement). -/
def baseline :=
  ψ ((((H.star.years I).scene U H.G H.recd).gen c).obj y.O.root)

/-- At offset h: heard the record law on a high test,
knowing either the whole-system intercept or a low test.
No shift assumption needed on the low test. -/
def PairingTests (h : Offset S.n k) (α : ℂ) (N : ℚ) : Prop :=
  ∃ q, H.Clear D r false q ∧ p.v.ShiftsTo q.v h ∧
    ∃ b d, α = -(H.factor : ℂ) * d ∧
      ∃ t : ℚ, N < t ∧ H.Heard q y ψ b d t ∧
        (b = H.baseline y ψ ∨
        ∃ s q', N < s ∧ s < t ∧ N * s < t ∧ H.Clear D r false q' ∧ H.Heard q' y ψ b d s)

def Decode (Ω : Anchor.Plaque S) (L : Offset S.n k → ℂ) : Prop :=
  ContinuousOn L (closure (Ω : Set (Offset S.n k))) ∧
    ∀ g ∈ closure (Ω : Set (Offset S.n k)), ∀ V ∈ 𝓝 (g, L g), ∀ N : ℚ,
      ∃ h α, (h, α) ∈ V ∧ H.PairingTests D r p y ψ h α N

variable {H D r p y ψ}
variable {Ω : Anchor.Plaque S} {L : Offset S.n k → ℂ}

lemma Reader.decode (read : H.Reader D r p y ψ Ω L) : H.Decode D r p y ψ Ω L := by
  refine ⟨read.1, ?_⟩
  intro g hg V hV N
  obtain ⟨h, q, hc, shift, b, d, mem, s, t, ns, st, gap, low, high⟩ := read.2 g hg V hV N
  exact ⟨h, _, mem, q, hc, shift, b, d, rfl, t, ns.trans st, high,
    .inr ⟨s, q, ns, st, gap, hc, low⟩⟩

lemma decode_of_dense
    (cont : ContinuousOn L (closure (Ω : Set (Offset S.n k))))
    (samples : ∀ N : ℚ, ∃ A, closure A = closure (Ω : Set (Offset S.n k)) ∧
      ∀ h ∈ A, H.PairingTests D r p y ψ h (L h) N) :
    H.Decode D r p y ψ Ω L := by
  refine ⟨cont, ?_⟩
  intro g hg V hV N
  obtain ⟨A, ha, sample⟩ := samples N
  rw [← ha] at cont hg
  have hf : Tendsto (fun h => (h, L h)) (𝓝[A] g) (𝓝 (g, L g)) :=
    continuousWithinAt_id.prodMk ((cont g hg).mono subset_closure)
  have : (𝓝[A] g).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hg
  obtain ⟨h, mem, hA⟩ := ((hf.eventually hV).and
    (eventually_mem_nhdsWithin (a := g) (s := A))).exists
  exact ⟨h, _, mem, sample h hA⟩

end Station
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
