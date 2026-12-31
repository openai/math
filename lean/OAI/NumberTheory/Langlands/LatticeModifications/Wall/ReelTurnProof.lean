module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.RotorTip
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.DyeTrim
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelTurn

/-!
# Rotation of the legend
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space Mint uBranch SlotLevel Filter

lemma turn_resetWord (R : Roster) [ChowBM R.k] [Biv (Space R.k)]
    {a b : ℕ} {w w' u v : List (Step R.n R.E)}
    (e : w = u++v) (e' : w' = v.map (Step.map R.σ) ++ u)
    (ea : v.length + a ≤ b)
    (x : Op (bounded R.p R.k R.σ w' a).toPt) :
    resetWord R e (x.post (bounded.turned _ _ _ u v e e' ea) rfl) =
      (resetWord R e' x).post (bounded.unrotate _ _ _ u v ea) rfl := by
  subst w w'; rfl

namespace Shape.Rotor

variable {R : Roster} [ReelBase R]
  [ChowBM R.k] [Biv (Space R.k)] [TrayAPI R.p R.k R.n R.E]
  {S : Shape R} {a : ℕ} {q : Eon}
  {p : Eon} {b : ℕ} {r : S.Rotor}
  {lo : q.Valid r.dst a} {hi : p.Valid S b} {i : R.I} {u v : List (Step R.n R.E)}
  {t t' l l' s s' : ℕ}
  (L : lo.Stamp i (v.map (Step.map R.σ) ++ u) t l s)
  (H : hi.Stamp i (u++v) t' l' s')
  (h : (r.wheel i).Ahead u v)
  {Y : Node R.k} {high : Y.Map (hi.node i Unit)}
  {f} {F : GD.Map Y.gd (r.dst.gd q.l) f}

variable [ReelLegend R] [Orientation R.k] [MarkerOrientation R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [EAPI R.k] [ReelTap R]
  [BMLaws (Space R.k)] [CycleAPI R.k] [ReelTrim R] [Zariski S.auxiliary]
  [Transfer.Courier R.p R.k R.n R.E]
  [TransferLaw R.p R.k R.n R.E] [SageRotor R]

include L H in
lemma turnTip
    (ea : v.length + a ≤ b)
    (et : (t : ℕ∞) ≤ t') (el : uAtlas.Room v l l')
    (es : uAtlas.Room v s s')
    (hp : r.Payload (hi.grounded i high) F) :
    ∃ P : lo.Palm hi i (fun c d => r.Halo c d)
          (-(v.map Step.charge).sum) high F,
      ∀ (e : (S.profile i).Aux → ℕ) (x : r.dst.Scroll i a),
        P.low.pull (lo.legend i e x) =
          ((R.p : ℚ) ^ wordDim v) • high.pull (hi.legend i e
            (x.post (bounded.turned _ _ _ u v h.src h.dst ea) rfl)) := by
  have hv := TransferLaw.turn (p := R.p) (k := R.k) R.σ L.level H.level ea et el es
  obtain ⟨P,c⟩ := lowTip L H h ea et el es hv.valid hp
  refine ⟨P,fun e x => ?_⟩
  let y : S.Scroll i b := x.post (bounded.turned _ _ _ u v h.src h.dst ea) rfl
  let n := (R.p : ℚ) ^ wordDim v
  have key : P.low.pull (lo.legend i 0 x) = n • high.pull (hi.legend i 0 y) := by
    rw [← L.petal, ← c.pull_eq, Node.Map.pull_trans, Transfer.Courier.petal hv,
      map_smul, ← H.petal]
    unfold y
    rw [turn_resetWord]
    rfl
  have : Zariski r.dst.auxiliary := ‹Zariski S.auxiliary›
  have f0 := hi.ground_trim i high
  have align := (congrArg (· ≫ r.dst.trimmings lo.fits) P.over).trans
    ((SageRotor.nimble hp).aux hi.fits lo.fits).symm
  rw [lo.legend_trim _ _ f0 align, hi.legend_trim _ _ f0 rfl, key,map_smul]
  rfl

end Shape.Rotor

variable (R : Roster) [ReelBase R] [ChowBM R.k] [Biv (Space R.k)]
  [TrayAPI R.p R.k R.n R.E]
  [ReelLegend R] [Orientation R.k] [MarkerOrientation R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [EAPI R.k] [ReelTap R]
  [BMLaws (Space R.k)] [CycleAPI R.k] [ReelTrim R]
  [Transfer.Courier R.p R.k R.n R.E]
  [TransferLaw R.p R.k R.n R.E]
  [SageRotor R]

lemma reelTurn (zar : ∀ S : Shape R, Zariski S.auxiliary) : ReelTurn R where
  turn_palm := by
    intro S q a b r lo i u v h ea
    let s : Eon := ⟨q.t,q.m + r.dst.buffer + v.length + v.length + 1,1⟩
    filter_upwards [eventually_ge_atTop s] with p le
    intro hi Y high _ f F hp
    let L : lo.Stamp i (v.map (Step.map R.σ) ++ u) _ _ _ := ⟨h.dst,rfl,rfl,rfl⟩
    let H : hi.Stamp i (u++v) _ _ _ := ⟨h.src,rfl,rfl,rfl⟩
    have m : q.m + r.dst.buffer + v.length + v.length + 1 ≤ p.m := by
      exact_mod_cast (Eon.m_le le)
    refine Shape.Rotor.turnTip L H h ea (show (s.t : ℕ∞) ≤ p.t from Eon.t_le le) ?_ ?_ hp <;>
      (unfold uAtlas.Room; norm_cast; omega)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
