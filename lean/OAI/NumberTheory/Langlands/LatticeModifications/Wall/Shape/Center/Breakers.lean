module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Calm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Chisel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Full
public import OAI.NumberTheory.Langlands.LatticeModifications.Wharf
import OAI.NumberTheory.Langlands.After

/-! # Residual return -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.OAI.NumberTheory.Langlands.Witt Polygon

variable {R : Roster} {S : Shape R} (c : S.Center)
  {A : R.Alg}

def safe (x : S.atlas ⊤ A) : Prop :=
  c.chisel (Matrices.map WittVector.constantCoeff (S.full x)) = 0

def trek (x : S.atlas ⊤ A) :=
  (Profile.VertexData.map (R.jetRat A) (x c.i)).travel (fun _ => Laurent.pu ..)

lemma trek_route (x : S.atlas ⊤ A) :
    Route (Laurent.pu ..) (c.strip (S.full x)) (c.trek x) := by
  intro i
  rw [trek,Profile.VertexData.travel_succ, mul_assoc]
  rfl

lemma safe_calm [PerfectRing A R.p] (x : S.atlas ⊤ A) (hx : c.safe x) :
    Calm x := by
  rw [safe,chisel,c.a.cutters_iff_test] at hx
  have hi : Function.Injective (algebraMap (WittVector R.p A) (Laurent R.p A)) :=
    Laurent.of_injective
  have ht : algebraMap (WittVector R.p A) (Laurent R.p A) (R.p) = (Laurent.pu R.p A).val :=
    map_natCast ..
  have hb := ((c.trek_route x).boundaries_iff (leg_p ..) hi ht c.a).mpr hx
  have e : Coset.mk (WittVector R.p A) 1 =
      Coset.mk _ (c.trek x (Fin.last _)) := Coset.sub_injective hi hb.last.symm
  obtain ⟨a,ha⟩ := Coset.mk_eq_mk.mp e
  rw [one_mul] at ha
  intro i
  rw [c.eq i]
  refine ⟨a * (S.full x c.i).last, ?_⟩
  rw [map_mul]
  exact congrArg (· * _) ha

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
