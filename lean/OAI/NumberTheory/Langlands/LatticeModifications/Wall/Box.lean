module

public import OAI.NumberTheory.Langlands.LatticeModifications.Roster
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneAct
import OAI.NumberTheory.Langlands.Witt.FrameResidue

/-! # Integral subgroup of a roster -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.OAI.NumberTheory.Langlands.Witt

namespace Roster

open Topology.Langlands

variable (R : Roster)

def JBox : Subgroup R.JAll := Subgroup.pi Set.univ (fun _ => J.unit ..)

lemma mem_JBox {j : R.JAll} : j ∈ R.JBox ↔ ∀ i, j i ∈ J.unit .. :=
  ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩

open MeasureTheory
variable [R.Valid]

lemma JBox_co : IsCO R.JBox := by
  constructor
  · exact isCompact_univ_pi fun _ => J.Valid.co.isCompact
  · exact isOpen_set_pi Set.finite_univ fun _ _ => J.Valid.co.isOpen

lemma haar_JBox : R.Haar (R.JBox : Set R.JAll) = 1 := by
  unfold Haar
  rw [show (R.JBox : Set R.JAll) = Set.univ.pi (fun _ => (J.unit R.p R.k R.n R.σ : Set R.J)) from rfl,
    Measure.pi_pi]
  exact Finset.prod_eq_one fun _ _ => J.Valid.one

end Roster

namespace FieldOver
variable {G : Ground} (F : FieldOver G) {j : G.J}

lemma lift_unit (h : j ∈ J.unit ..) :
    ∃ g, Gauge.map (algebraMap F.W F.Frame) g = F.gauge j := by
  obtain ⟨g,hg⟩ := h
  let f := algebraMap G.k (unitBall F.K)
  refine ⟨Gauge.map (WittVector.map f) g, ?_⟩
  change Gauge.map Witt.Frame.of (Gauge.laurent _) =
    Gauge.map Witt.Frame.of (Gauge.map (Laurent.map f) (J.gauge j))
  change Gauge.laurent g = _ at hg
  rw [← hg,Gauge.laurent_map]


open Gauge

lemma mem_unit_of_close {d : ℝ} (hd : 0 < d)
    (h : Coset.Close (F.depth d) (Coset.mk F.W 1) (Coset.mk F.W (F.gauge j))) :
    j ∈ J.unit .. := by
  let red := unitBall.residue F.K
  let f := red.comp (algebraMap G.k _)
  suffices h : (map (Laurent.map f) (J.gauge j)).Bounded 0 by
    have hi := RingHom.injective f
    obtain ⟨h₁,h₂⟩ := h
    rw [← map_inv] at h₂
    exact J.mem_unit.mpr ⟨fun e i k => (Laurent.fil_map_iff hi).mp (h₁ e i k),
      fun e i k => (Laurent.fil_map_iff hi).mp (h₂ e i k)⟩
  obtain ⟨g,hg⟩ := Coset.close_mk.mp h
  rw [one_mul] at hg
  apply Gauge.bounded_zero_iff.mpr
  refine ⟨map (WittVector.map red) g, ?_⟩
  rw [Gauge.laurent_map,Laurent.map_comp,map_comp_apply]
  ext e i k
  have eq := congrArg (fun x => (x e).val i k) hg
  have he := Ideal.Quotient.eq.mp eq
  have hd' : 0 < d / Real.log G.p := div_pos hd (Real.log_pos <| Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out))
  have h := Witt.Frame.red_eq_zero hd' he
  rw [map_sub,sub_eq_zero] at h
  exact ((Witt.Frame.red_of _).symm.trans h).trans (Witt.Frame.red_of _)

end FieldOver
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
