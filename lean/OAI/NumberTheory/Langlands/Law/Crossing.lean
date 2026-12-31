module

public import OAI.NumberTheory.Langlands.Law.KernelLow
public import OAI.NumberTheory.Langlands.Law.JoinReduction
import OAI.NumberTheory.Langlands.Mixing
import OAI.NumberTheory.Langlands.UFrame.RankedFlat

/-!
# Construct the crossing for joining
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open scoped Ac
open ActionA

variable [Serre.Available.{0}]
  {A B C D : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  {I : Type} {V : UFrame I}

private theorem twice_real {N : Type} (W : UFrame N)
    (Z : AF C (Step W (Step V A))) :
    Realizable (observe Z ((V.rankedDiag A).seq (W.rankedDiag _))) := by
  rw [← observe_post _ _ (j := W.rankedFlatT (fun _ => V) (fun _ _ => A))
    (W.rankedFlat_scales _ _)]
  change Realizable (observe _ ((V.rankedDiag A).seq
    ((W.rankedDiag _).seq (W.rankedFlat _ _))))
  rw [W.rankedDiag_seq_flat,UFrame.Reindex.rankedDiag_seq]
  exact step_realizable _

private theorem via_observe (M : AF C A) (j : AF B A) {Y : Step V A}
    (y : len _ Y = 1) :
    observe (M.seq (via V Y)) (j.seq (V.rankedDiag _)) = observe M j := by
  change observe (amp (M.seq (V.rankedDiag _)) Y) _ = _
  rw [observe_battery _ _ y]
  exact observe_post _ _ (j := V.rankedDiagT A) (V.rankedDiag_scales A)

omit [Serre.Available] in
private theorem center_score {K : Ac.{0}} [Abel K] [Measured K]
    {M N : AF C B} {j : AF B K} (t : AT (M.seq j) (N.seq j)) (x : C) :
    Pivot.points t ((Pivot.center M N x).map j) = (len K).rk (t.app x) := by
  simp [Pivot.points,Pivot.center,Pivot.block,Pivot.map]

variable {S : ActionA C A} {U : ActionA B A} {T : ActionA D A}
  {F : ModFun S U} {G : ModFun S T} {J : ModCocone F G}
  {P : TLaw B A} {Q : TLaw D A}

variable [AllLengths A] [Calc] [Conic]
  (balance : ShiftBalance A) (hg : J.Good)
  (hp : Compatible U P) (hq : Compatible T Q)
include balance hg hp hq

omit [Serre.Available] in
private theorem apply_cross {K : Ac.{0}} [Tensor K] [Abel K] [Measured K] (j : TFun A K)
    (real : ∀ Z : AF J.cat K, Realizable (observe Z j.toAF))
    (M : AF B K) (N : AF D K) (m : observe M j.toAF = P) (n : observe N j.toAF = Q)
    (t : AT (F.toAF.seq M) (G.toAF.seq N))
    (h : ∀ x r, KernelBound S (P.pull F) (Q.pull G) x r →
      (P.pull F).mass x - r ≤ (len K).rk (t.app x)) :
    ∃ T, IsJoining J P Q T := by
  obtain ⟨L⟩ := hg.extends_diagram M N t
  refine join_of_crossing balance hg hp hq (R := observe L.lift j.toAF)
    ⟨real _, (observe_iso L.left (.refl _)).trans m, (observe_iso L.right (.refl _)).trans n⟩ ?_
  intro x r w
  rw [observe_rk, (len K).respectsSplit.sq _ _ (L.edge x)]
  exact h x r w

variable [QLinear A] [Pivot.API] (hs : HasSeed A)
include hs

private theorem after_step {M : AF B (Step V A)} {N : AF D (Step V A)}
    (m : Descends P M) (n : Descends Q N) :
    ∃ T, IsJoining J P Q T := by
  obtain ⟨_,⟨_,W,Y,t,y,rfl⟩,h⟩ := Pivot.API.attain (hs.step V) (F.toAF.seq M) (G.toAF.seq N)
  refine apply_cross balance hg hp hq ((V.rankedDiagT A).seq (W.rankedDiagT _))
    (fun Z => twice_real W Z) (M.seq (via W Y)) (N.seq (via W Y))
    ((via_observe M (V.rankedDiag A) y).trans m.observe)
    ((via_observe N (V.rankedDiag A) y).trans n.observe) t ?_
  intro x r w
  rw [← center_score t x]
  apply (h (Pivot.center _ _ x) _).mpr
  exact KernelBound.center_low (hp.modFun F).balanced (m.pull F.toAF)
    (hq.modFun G).balanced (n.pull G.toAF) w

omit hg hp hq
public theorem join_crossing [LadderAPI] : JoinPrinciple A := by
  intro B C D S U T F G J hg P Q hp hq
  obtain ⟨_,v,_, -,m⟩ := hp.realizable.descends hs
  obtain ⟨_,w,_, -,n⟩ := hq.realizable.descends hs
  exact after_step balance hg hp hq hs (m.reindex (v.prodFst w)) (n.reindex (v.prodSnd w))

end OAI.NumberTheory.Langlands.Law

