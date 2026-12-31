module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Recital

/-!
# Reading by dynamic samples

At offset samples from X to Y, play two widely separated tests of marking order
and read a would-be coefficient in the record formula. This reflects the argument around line 920 — for each representative use positive dyadic
positions e in range each chosen fixed, hence can widen arbitrarily
the ratio between the two tests.

No need to ask all dynamic samples in the patch. But also give a
criterion for ones that are — then can use continuity.
-/

@[expose] public section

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

namespace Station

variable {U : UFrame I} (H : Station W U)

open Filter _root_.Topology Set

variable (D : Daylight S) (r : Wall.Reservoir)
  (p : H.Pulse) {c : Seal.Mode} {e : H.spool} (y : H.Y c e) (ψ : y.hall.cat → ℂ)

def Reader (Ω : Anchor.Plaque S) (L : Offset S.n k → ℂ) : Prop :=
  ContinuousOn L (closure (Ω : Set (Offset S.n k))) ∧
    ∀ g ∈ closure (Ω : Set (Offset S.n k)), ∀ V ∈ 𝓝 (g, L g), ∀ N : ℚ,
      ∃ h q, H.Clear D r false q ∧ p.v.ShiftsTo q.v h ∧
        ∃ b d, (h, -(H.factor : ℂ) * d) ∈ V ∧
          ∃ s t : ℚ, N < s ∧ s < t ∧ N * s < t ∧
            H.Heard q y ψ b d s ∧ H.Heard q y ψ b d t

variable {H D r p y ψ}
variable {Ω : Anchor.Plaque S} {L : Offset S.n k → ℂ}

/-- If samples are given densely in the patch, continuity of the proposed
coefficient suffices. The dense set can depend on the required scales. -/
lemma reader_of_dense
    (cont : ContinuousOn L (closure (Ω : Set (Offset S.n k))))
    (samples : ∀ N : ℚ, ∃ A, closure A = closure (Ω : Set (Offset S.n k)) ∧
      ∀ h ∈ A, ∃ q, H.Clear D r false q ∧ p.v.ShiftsTo q.v h ∧
        ∃ b d, L h = -(H.factor : ℂ) * d ∧
          ∃ s t : ℚ, N < s ∧ s < t ∧ N * s < t ∧
            H.Heard q y ψ b d s ∧ H.Heard q y ψ b d t) :
    H.Reader D r p y ψ Ω L := by
  refine ⟨cont, ?_⟩
  intro g hg V hV N
  obtain ⟨A, ha, sample⟩ := samples N
  rw [← ha] at cont hg
  have hf : Tendsto (fun h => (h, L h)) (𝓝[A] g) (𝓝 (g, L g)) :=
    continuousWithinAt_id.prodMk ((cont g hg).mono subset_closure)
  have : (𝓝[A] g).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hg
  obtain ⟨h, mem, hA⟩ := ((hf.eventually hV).and
    (eventually_mem_nhdsWithin (a := g) (s := A))).exists
  obtain ⟨q, hc, hs, b, d, hL, test⟩ := sample h hA
  exact ⟨h, q, hc, hs, b, d, by rw [← hL]; exact mem, test⟩

lemma reader_of_recital
    (cont : ContinuousOn L (closure (Ω : Set (Offset S.n k))))
    {A} (ha : closure A = closure (Ω : Set (Offset S.n k)))
    (samples : ∀ h ∈ A, H.Recital D r p y ψ h (L h)) :
    H.Reader D r p y ψ Ω L := by
  refine reader_of_dense cont fun N => ⟨A, ha, ?_⟩
  intro h hh
  obtain ⟨q, hc, hs, b, d, hL, freq⟩ := samples h hh
  obtain ⟨s, e, gs⟩ := (freq.and_eventually (eventually_gt_atTop N)).exists
  obtain ⟨t, e', gt, big⟩ := (freq.and_eventually
    ((eventually_gt_atTop s).and (eventually_gt_atTop (N * s)))).exists
  exact ⟨q, hc, hs, b, d, hL, s, t, gs, gt, big, e, e'⟩

end Station
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
