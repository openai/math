module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pay
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Permit.Run

/-!
# All carriers fly
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac NNReal Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Matching Ranked Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D} {g : Gallery D} {E : N}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]
variable {w : Ctx Noise} {X Y : M.Sq w.pos} {x : M.Probe w.pos}
variable {σ : Type} [Fintype σ] {r : Roster w E σ}

section
variable {S : Stage M N C} {Z : C}

def Stage.CutIn.gate (s : S.CutIn r Z) : Gate (Sb Z) (Sb (S.room w E)) where
  up := s.inc.push
  dn := s.inc.pull
  bot := Mor.push_bot _
  meet := s.monic.push_inf
  rank := (len C).sb_push_monic s.monic
  ret h := by rw [Mor.push_top] at h; rw [Mor.push_pull,inf_eq_left.mpr h]

omit [Abel N] [Measured N] [TensorMeasured N] in
lemma Stage.CutIn.top (s : S.CutIn r Z) : s.gate.up ⊤ = S.carrier r :=
  (Mor.push_top _).trans s.range

omit [Abel N] [Measured N] [TensorMeasured N] in
lemma Stage.CutIn.none (s : S.CutIn r Z) (G : FlagChain (Sb Z) 0) :
    S.euler r X Y = 0 := by
  have c : S.carrier r = ⊥ := by
    rw [← s.top, ← G.cut_last,show Fin.last 0 = 0 from rfl,G.cut_zero,s.gate.bot]
  refine Finset.sum_eq_zero (fun i hi => ?_)
  have l : S.sector r i ≤ S.carrier r := Finset.le_sup hi
  rw [c,le_bot_iff] at l
  rw [l, show (len C).sb (⊥ : Sb (S.room w E)) = 0 from Sb.rk_bot _, zero_mul]

end

namespace House.Built
variable [TensorMeasured C] [SurfaceTheorem] [HeraldTheorem] [PriceTheorem] [GrowthTheorem]
variable {H : House g V C} (b : H.Built) {A : ℝ}

abbrev sky : H.theater.Horizons := b.horizon b.tested

lemma permitted (hr : r.Split) {Z : C} (s : H.theater.CutIn r Z)
    {d : M.Probe w.pos → H.theater.Deg w E} (h : ∀ x, b.sky.Here x (d x))
    (u : (b.sky.kite (b.laws b.tested) s h).Bounded A)
    (p : M.PD Y) :
    Permit (H.hall w E) s.gate (b.sky.kite (b.laws b.tested) s h)
      A Y (g.star w) (D.runner r .univ) (D.income r Y) where
  resident := b.resident
  reg _ := .rfl
  vert _ := rfl
  hires x := ⟨d x,h x,fun _ => rfl⟩
  support := u
  pd := p
  formula := (D.anchored_runner (hr.apart _)).formula
  top := (b.runnerRecipe (hr.apart _)).trans s.top.symm
  width := by
    have e : (b.sky.kite (b.laws b.tested) s h).d Y ⊤ = D.proceeds r (center M w) Y := by
      rw [← b.proceeds hr p.psd, ← s.top]; rfl
    rw [e]; exact D.width hr p.psd
  earned := b.earned r Y
  accord := b.resident.toAudible.box hr p.psd

theorem flies : b.sky.Flying (b.laws b.tested) := by
  intro σ _ w E r hr Z s d h A pA u n G hg Y p B pB c hc
  cases n with
  | zero => exact Kite.noSteps G c (fun _ => s.none G) B pB
  | succ n =>
    exact (b.permitted hr s h (b.sky.kite_bounded _ s h pA u) p).drive
      (b.sky.kite_laws ..) (Nat.succ_pos n) hg hc B pB

end House.Built
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
