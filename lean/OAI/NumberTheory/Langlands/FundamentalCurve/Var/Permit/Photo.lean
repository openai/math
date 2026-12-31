module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Film
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Cruise

/-!
# Step snapshots
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac NNReal Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D} {g : Gallery D}
variable {m d : Machine D.P} {E : N}
variable {T : Rule m E} {X : M.Sq m.A.pos} {z : M.Rect m.A.pos Unit}
variable {k total : ℝ}
variable {L Q : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice Q] [Ranked Q] [CutOK Q]

open Slide Parlor
variable {ι : Type} [Fintype ι]
variable [MetricSpace Q] [RankMetric Q] {P : Parlor g V ι E Q} {K : Kite M ι L}
variable {Y : M.Sq ι} {b : Gate L Q} {B : Book g ι m}
variable {x v : M.Probe ι} {A R : ℝ}
variable {income : ℝ → M.Probe ι → ℝ}

variable {J : Shape}

variable {n : ℕ} {F : Table T n} {G : FlagChain L n}
variable {p q : Price n} {i : Fin n} {l : ℝ}

variable {y : Fin (n+1) → ℝ} {η δ : ℝ}

namespace Permit
variable [SurfaceTheorem] [PriceTheorem]
variable (a : Permit P b K A Y B T income) (bo : OnBox B V T Y income k R)
  (sh : F.Shows (b.dn ∘ P.view B) G) (pR : 0 ≤ R)
  (ck : Click (R-1) p q i l) (hx : ‖x‖ ≤ R-1)
include a

omit [RankMetric Q] [CutOK L] [SurfaceTheorem] [PriceTheorem] in
lemma up_cut (sh : F.Shows (b.dn ∘ P.view B) G) (j) :
    b.up (G.cut j) = P.view B (F.cut j) := by
  rw [← sh.cut]; exact a.read_ret (F.inside _).2

variable [GrowthTheorem] [Nonempty ι]
include sh

omit [CutOK L] in
private lemma film (p : Price n) (i : Fin n) (pl : 0 < l) (k R : ℝ) (x v : M.Probe ι) :
    let path := F.ray V B Y k R x v p i l
    ∃ t : G.Cell i, K.reg t.val ∧
      (∀ u : F.Cell i, path 0 u.rule = l * rk (t.val ⊓ (sh.cell u).val)) ∧
      ∀ η, 0 < η → ∀ᶠ h in 𝓝[>] (0:ℝ),
        path h (F.cut i.succ) - path 0 (F.cut i.succ) ≤ h*l*(K.d Y t.val + η) := by
  obtain ⟨t,c,lo,hi,e,w⟩ := F.film P a.resident B a.pd k R x v p i pl
  rw [← a.up_cut sh] at lo hi
  have et := b.ret (hi.trans (b.le.mpr le_top))
  refine ⟨⟨b.dn t,b.le.mp (lo.trans et.ge),b.le.mp (et.le.trans hi)⟩,?_,?_,?_⟩
  · change K.reg (b.dn t)
    rwa [a.reg,et]
  · intro u
    rw [e]
    congr 1
    change _ = rk (b.dn t ⊓ b.dn (P.view B u.rule))
    rw [← b.rank,b.meet,et,a.read_ret u.inside.2]
  · simpa only [a.vert,et] using w

include bo pR ck hx

omit [CutOK L] [RankMetric Q] sh [GrowthTheorem] [Nonempty ι] in
private lemma shift_eq :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      F.ray V B Y k R x v p i l h (F.cut i.succ) =
        F.path V B Y k R h (x + h • v) (shift q (h*rent Y v)) -
        F.path V B Y k R h (x + h • v) (shift p (h*rent Y v)) +
        l * D.mass (F.cut i.castSucc) (B.turn Y h) := by
  have r : ∀ᶠ h in 𝓝 (0:ℝ), |h*rent Y v| < 1 :=
    (show ContinuousAt (fun h => |h*rent Y v|) (0:ℝ) by fun_prop).eventually
      (eventually_lt_nhds (by simp))
  have s : ∀ᶠ h in 𝓝 (0:ℝ), ‖x + h • v‖ < R :=
    (show ContinuousAt (fun h => ‖x + h • v‖) (0:ℝ) by fun_prop).eventually
      (eventually_lt_nhds (by simp; linarith))
  filter_upwards [a.staged bo,mem_nhdsWithin_of_mem_nhds r,mem_nhdsWithin_of_mem_nhds s]
    with h w hr hs

  obtain ⟨ep,eq⟩ := (w _ hs.le).respond ck pR hr.le F
  rw [Table.path,eq,ep]
  rfl

lemma capture (walk : F.Afloat B Y y η) (pη : 0 < η) (sm : (1+5*R)*η ≤ δ)
    (v) (c : F.Cell i) :
    ∃ t, K.Photo G Y (y i.castSucc) δ (F.path V B Y k R)
      x v p q l (sh.cell c) t := by
  obtain ⟨t,ht,ev,w⟩ := a.film sh p i ck.pos k R x v
  have xx : ‖x‖ ≤ R := by linarith
  have ven := a.venue bo xx
  let f := F.hit V B.X (B.link x) k R p i l 0
  have box_more {p : Price n} (h : Box (R-1) p) : Box R p := ⟨h.1,h.2.trans (by linarith)⟩
  have ep : K.W G x p = f (F.cut i.castSucc) ∧ K.W G x q = f (F.cut i.succ) := by
    rw [← a.zero bo sh pR xx (box_more ck.before), ← a.zero bo sh pR xx (box_more ck.after),
      Table.path,B.turn_zero]
    have st : Staged V B.X (B.link x) T k (income 0 x) :=
      ⟨_,_,_,_,_,_,_,ven⟩
    have e (p : Price n) : shift p 0 = p := funext fun _ => add_zero _
    simpa only [e,f] using st.respond ck pR (s := 0) (by simp) F
  have ranklo : rk (G.lo i) = D.mass (F.cut i.castSucc) B.X := by
    rw [FlagChain.lo, ← sh.cut, ven.rank (F.inside _),mul_one]
  have value (u : F.Cell i) :
      f u.rule - K.W G x p = l * rk (t ⊓ sh.cell u) := by
    specialize ev u
    simp only [Table.ray,B.turn_zero,zero_smul,add_zero,zero_mul] at ev
    rw [RankIcc.rk_eq,RankIcc.val_inf,ranklo,mul_sub,← ev,ep.1,add_sub_cancel_right]
  refine ⟨t,ht,?_,?_,?_⟩
  · have e := value (F.hi i)
    have top : sh.cell (F.hi i) = ⊤ := RankIcc.val_injective (sh.cut i.succ)
    rw [top,inf_top_eq] at e
    rw [ep.2]
    exact e
  · intro u hu
    have c := ven.hit_value ck pR sh c u hu
    rw [mul_one] at c
    refine c.trans ?_
    rw [← value,add_sub_cancel]
  · filter_upwards [a.shift_eq (F := F) bo pR ck hx (v := v),
      w η pη, walk.lower,self_mem_nhdsWithin] with h eq m hw (ph : 0 < h)
    specialize hw i.castSucc
    unfold Table.volume at hw
    rw [eq] at m
    unfold f at ep
    conv at m =>
      lhs; rhs
      simp only [Table.ray,B.turn_zero,zero_smul,add_zero,zero_mul]
      rw [← ep.2, ← ep.1]
    have ds : l*(η+η) ≤ δ := by
      refine le_trans ?_ sm
      rw [← two_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [ck.len]) pη.le
    rw [div_le_iff₀ ph]
    linarith only [m,mul_le_mul_of_nonneg_left hw ck.pos.le, mul_le_mul_of_nonneg_left ds ph.le]

end Permit
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
