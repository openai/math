module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.ColorAPI.Color
public import OAI.NumberTheory.Langlands.Digit.API
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Echo
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.SeatEval
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Instantiating receivers: echo marked by drawings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open EN Lab Passive ArithmeticIntersections Arith Meters

section
variable {p : Nat.Primes} [HaveSun]
    {B : Base} [B.R.Full] {T : PlaceTower}
    {N : Sky finiteKit B.R} (G : GLift N) [G.Good]
    {M : Sky.Screen B N (Physical.script T)}
    {e : (B.prime p).Eval}

private lemma drawing_teeth
    (hm : M.Valid Set.univ Physical.rate 1)
    {D : ALab finiteKit} [Digit.PPower p D]
    {J : RowInk e (G.row 1 D.lab)} (hj : Wet (M.mark G Physical.stencil) J)
    (b : State (N.fiber e) D.lab)
    {V} (hv : Drawing D V)
    (hd : ∃ d, ∀ z, ‖z‖ < 1 →
      dist b ((Physical.model (M.eval e)).read D (V z)) = d) :
    Teeth J (echo G e b) (fun z => echo G e ((Physical.model (M.eval e)).read D (V z))) := by
  obtain ⟨S,hS,h⟩ := hj
  obtain ⟨d,hd⟩ := hd
  intro U hU hu
  let F (z : Ground p) := (Physical.model (M.eval e)).read D (V z)
  refine h.tooth (G.fiber 1 e b) hU (f := fun z => G.fiber 1 e (F z)) ?_ ?_
  · have hrun : (M.run G 1).mark Physical.stencil ≤ M.mark G Physical.stencil :=
      le_iSup (fun t => (M.run G t).mark Physical.stencil) 1
    apply hrun p e S U (G.row 1 D.lab)
    let i (z : Ground p) : (Physical.script T).samples.Name p := ⟨D,V z⟩
    have he : (fun z => G.fiber 1 e (F z)) = (fun z => (M.run G 1).eval e (i z)) := by
      funext z
      exact (G.eval 1 e _ (hm.reg trivial (i z))).symm
    rw [he]
    have moves := hv.movesOn ((Set.subset_univ U).trans hS.domain.3) hU
      (hS.coord.mono (Set.subset_univ U)) (fun z hz => (hu z hz).le)
    change Stencil.Gen Physical.stencil p S U e.system (G.row 1) ((M.run G 1).eval e) _ _
    exact Stencil.Gen.mk (A := D.lab) (fun z => .mk (i z)) (Physical.Motion.mk D V moves)
  · exact ⟨ProbabilityTheory.gaussianReal 0 (d^2).toNNReal,fun z hz => by
      have he : dist b (F z) = d := hd z (hu z hz)
      rw [G.fiberLaw,he]
      simp⟩

end

attribute [local instance] BTMetric.rankCC BT.cat

theorem colorAPI [SensorAPI] [Digit.API] : ColorAPI where
  shade := by
    intro ℓ _ ι _ _ ρ hρ
    obtain ⟨w,_,c,_,hl⟩ := hρ.lift
    refine ⟨max 1 (cost ℓ w c),lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
    intro _ _ B _ _ T N G M hg hm p K m t L D E a safe e C hs Y y Q J hq hj
    let S := Physical.model (M.eval e)
    have hv : S.Valid 1 := valid_model_eval hm e
    have ho : echo G e (melody S ℓ m t D E 0) = y := by
      rw [melody,mul_zero,anchor_zero]
      rfl
    apply Receiver.shade _ hj.ok hs hl safe (f := echo G e) (S := S)
    apply echo_receiver G e hv safe.m_pos safe.T_pos safe.killD ho hq
    intro V hp hV hd
    have : Digit.PPower p (D.prod E) :=
      ⟨m,by rw [hp]; exact Killed.prod safe.killD safe.killE⟩
    rw [←ho]
    exact drawing_teeth G hm hj _ hV hd

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
