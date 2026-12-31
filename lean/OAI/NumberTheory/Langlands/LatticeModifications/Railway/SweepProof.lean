module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkerSweepLaw.Sweep
public import OAI.NumberTheory.Langlands.LatticeModifications.Railway.Rail.Linked.Express
import OAI.NumberTheory.Langlands.LatticeModifications.Railway.Train
import OAI.NumberTheory.Langlands.LatticeModifications.Railway.RailCart

/-! Sweeping through a gear. -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Railway
open AG Space uBranch

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}
  {a t l : ℕ} {w u v : List (Step n E)}

variable (p k n E)
    [ChowBM k] [Biv (Space k)] [ProperCancel (Space k)]
  [MarkProper p k n E] [PairProper p k n E]
  [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
  [JetOrientation p k n E] [JetOrientationLaws p k n E]
  [MarkerOrientation p k n E] [MarkerOrientationLaws p k n E]
  [JetHomotopy p k n E] [JetAcyclic p k n E] [LoftLaw p k n E]

theorem markerSweepLaw : MarkerSweepLaw p k n E where
  sweep {σ A u v B a t l} r s c x := by
    obtain ⟨M,hm,hs⟩ := gear_action p k (reach r) (reach s)
    let b := bounded.path p k σ (A ++ (u ++ B)) a
    let p₀ := gear.fst p k A u v B
    let h := pb.isPullback p₀ b
    let R : Rail σ r (uGear.body p k σ A u v B l) (pb.fst p₀ b) (uGear.seat p k σ A u v B a t l) M :=
      ⟨p₀,hm,_,uGear.isPullback ..,_,h,_,(uGear.rim_pb ..).flip⟩
    have e : p₀ ≫ chain.ends .. = gear.snd p k A u v B ≫ chain.ends .. :=
      gear.full .. ≫= pair.condition
    let S : Rail σ s (uGear.body p k σ A u v B l) (pb.fst p₀ b) (uGear.seat p k σ A u v B a t l) M :=
      ⟨gear.snd ..,hs,uGear.snd ..,
        crossover (uGear.isPullback ..) e rfl uGear.snd_path.symm,
        _,cross_cart h e,_,(uGear.spoke_pb p k σ r s).flip⟩
    have z : R.Linked S := ⟨e =≫ prod.snd,rfl,(uGear.spoke_tagKey ..).symm⟩
    have hr : BProper R.leg := (pair.fst_proper ..).base (gear.isPullback ..)
    let d : Op R.leg := c.base (gear.isPullback ..)
    rw [Corr.in_gear _ _ (fun _ _ => pair.fst_proper ..)]
    change bounded.pd t l (bounded.act (Corr.transpose (z.mail d)) x) = _
    rw [z.express hr, Rail.run]
    dsimp only [d]
    erw [Op.base_base]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Railway
