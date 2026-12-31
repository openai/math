module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Basin
public import OAI.Topology.Langlands.CompactOpen
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof

/-!
# Stabilizer of a residual center
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Topology.Langlands

namespace Ground

open AG _root_.OAI.NumberTheory.Langlands.Witt
open scoped Laurent.PAdic

variable (G : Ground)

private lemma fixes (j : G.J) (f : Gauge G.n G.E (Laurent G.p G.k)) :
    Coset.mk (WittVector G.p G.k) f = Coset.mk _ (J.gauge j * f) ↔
    (f⁻¹ * (J.gauge j * f)).Bounded 0 := by
  rw [Coset.mk_eq_mk, Gauge.bounded_zero_iff]
  exact exists_congr fun _ => eq_inv_mul_iff_mul_eq.symm

private lemma one_open
    (x : Coset G.n G.E (WittVector G.p G.k) (Laurent G.p G.k)) :
    IsOpen {j : G.J | J.gauge j • x = x} := by
  obtain ⟨f⟩ := x
  change IsOpen {j : G.J |
    Coset.mk (WittVector G.p G.k) (J.gauge j * f) = Coset.mk _ f}
  let c (j : G.J) := f⁻¹ * (J.gauge j * f)
  have cc : Continuous c :=
    continuous_const.mul (J.continuous_gauge.mul continuous_const)
  have op (u : G.J → Gauge G.n G.E (Laurent G.p G.k)) (hu : Continuous u) :
      IsOpen {j | (Gauge.matrix (u j)).Fil (-0)} := by
    simp only [MatFamily.Fil,Set.ofPred_forall]

    exact isOpen_iInter_of_finite fun e => isOpen_iInter_of_finite fun i =>
      isOpen_iInter_of_finite fun j => (Laurent.isOpen_fil _).preimage (
        (Units.continuous_val.comp ((continuous_apply e).comp hu)).matrix_elem i j)
  convert (show IsOpen {j | (c j).Bounded 0} from (op _ cc).inter (op _ cc.inv)) using 1
  exact Set.ext fun j => eq_comm.trans (G.fixes j f)

lemma radioStab_isCO {P : Profile G.n G.E}
    (u : (Tags.rational G.p P G.σ G.k).String) :
    IsCO (G.radioStab u) := by
  have ho : IsOpen (G.radioStab u : Set G.J) := by
    have e : (G.radioStab u : Set G.J) = ⋂ i, {j | J.gauge j • u.lat i = u.lat i} :=
      Set.ext fun j => by
        change (G.traj j u = u) ↔ _
        rw [Set.mem_iInter]
        exact ⟨fun h i => congrFun (congrArg Tags.String.lat h) i, fun h => Tags.String.ext (funext h) rfl⟩
    rw [e]
    exact isOpen_iInter_of_finite fun i => G.one_open _
  obtain ⟨f,hf⟩ := Coset.mk_surjective (u.lat 0)
  obtain ⟨m,hm⟩ := Gauge.exists_bounded f
  refine ⟨(J.compact_bounded (m+0+m)).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ ho) (fun j (hj : G.traj j u = u) => ?_),ho⟩
  have e : J.gauge j • u.lat 0 = u.lat 0 := congrArg (·.lat 0) hj
  rw [← hf] at e
  simpa using (hm.mul ((G.fixes ..).mp e.symm)).mul hm.inv

end Ground


lemma Shape.Coast.stab_isCO {R : Roster} {S : Shape R} (y : S.Coast) :
    IsCO y.stab := by
  have c i := R.toGround.radioStab_isCO (y i)
  constructor
  · exact isCompact_pi_infinite (fun i => (c i).isCompact)
  · change IsOpen {j : R.JAll | ∀ i, j i ∈ R.toGround.radioStab (y i)}
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => (c i).isOpen.preimage (continuous_apply i)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

