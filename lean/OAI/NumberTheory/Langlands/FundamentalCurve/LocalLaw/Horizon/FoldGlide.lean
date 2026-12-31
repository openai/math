module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Latch

/-!
# Coupled tangents for the strut triangle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology Module LieAlg
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {J : Wheel G V} {B : Belt (Stage G)} {x : Stage G}

variable {i : Vertex}
abbrev Hinge (G : Type) [Group G] [TopologicalSpace G] := LieAlg G →ₗ[ℝ] LieAlg G

/-- A target function, stationary along rises if P. -/
private structure Level (B : Belt (Stage G)) (P : Prop) (w : V) (v : Stage G → V) : Prop where
  silk : Silk v 0
  at_zero : v 0 = w
  flat (a z) : P → crank B v 0 (rise a z) = 0

/-- Corresponding velocity function. -/
private structure Kick (K : Wheel G V) (B : Belt (Stage G)) (P : Prop) (Q : Hinge G)
    (i : Vertex) (w : V) (v : Stage G → V) : Prop where
  silk : Silk v 0
  at_zero : v 0 = (refR i)⁻¹ • w
  along (a z) : P → crank B v 0 (rise a z) =
    ((refR i)⁻¹ ^ 2) • (K (Q z) w - a • w)

variable {K : Wheel G V} {M : Stage G → (V →L[ℝ] V)} {P : Prop} {w : V} {Q Q' : Hinge G}

private lemma Kick.level {v} (p : Kick K B P Q i w v)
    (m : Latched K B Q' i M) (e : P → Q = Q') :
    Level B P w (fun x => M x (v x)) := by
  refine ⟨m.silk.act p.silk, ?_, ?_⟩
  · rw [p.at_zero,m.unit,smul_apply, one_apply_eq_self, smul_smul,
      mul_inv_cancel₀ (refR_pos i).ne',one_smul]
  · intro a z h
    rw [crank_act B m.silk p.silk,p.along a z h,p.at_zero,m.start,m.unit,e h,
      map_smul,sub_apply,smul_apply,one_apply_eq_self,smul_apply,
      one_apply_eq_self, smul_smul, sq, mul_inv_cancel_left₀ (refR_pos i).ne',
      ← smul_add,sub_add_sub_cancel,sub_self,smul_zero]

private lemma serve [CompleteSpace V] {F} (m : Latched K B Q' i M)
    (e : P → Q = Q') (t : Level B P w F) :
    ∃ v, Kick K B P Q i w v ∧ (fun x => M x (v x)) =ᶠ[𝓝 0] F := by
  obtain ⟨v,s,r⟩ := m.lit.un_latch t.silk
  have n := (refR_pos i).ne'
  have k : v 0 = (refR i)⁻¹ • w := by
    rw [eq_inv_smul_iff₀ n,← t.at_zero,← r.self_of_nhds,m.unit]; rfl
  refine ⟨v,⟨s,k,?_⟩,r⟩
  intro a z h
  have g := DFunLike.congr_fun (crank_congr B (show _ =ᶠ[𝓝 0] F from r)) (rise a z)
  rw [crank_act B m.silk s,t.flat a z h,m.start,k,map_smul,sub_apply,smul_apply,
    one_apply_eq_self,m.unit,smul_apply,one_apply_eq_self,
    add_eq_zero_iff_neg_eq,← smul_neg,neg_sub] at g
  rw [sq,← smul_smul,eq_inv_smul_iff₀ n,g.symm,e h]

namespace Struts

variable (S : Struts J)

def slack (x) := S.a x + S.b x - S.c x

lemma silk_slack : Silk S.slack 0 :=
  (S.first.silk.add S.second.silk).sub S.long.silk

lemma slack_zero : S.slack 0 = 0 := by
  rw [slack,S.first.zero,S.second.zero,S.long.zero]
  ring

lemma slack_nn : ∀ᶠ x in 𝓝 0, 0 ≤ S.slack x :=
  S.triangle.mono fun _ h => sub_nonneg.mpr h

private lemma falls (g : G) :
    ∀ᶠ x in 𝓝 0, ∀ v,
      gleam S.B x (axis G) (cord (yaw J g) v) S.a = 0 →
      gleam S.B x (axis G) (cord (yaw J g) v) S.b = 0 →
      gen S.B x (axis G) (cord (yaw J g) v) (drift G v) S.slack ≤ 0 := by
  filter_upwards [S.frame.silk.near,S.first.silk.near,S.second.silk.near,S.long.silk.near,
    S.first.warm S.frame (by decide) g, S.second.warm S.frame (by decide) g,
    S.long.warm S.frame (by decide) g] with x s a b c e f h v u w
  unfold slack
  rw [gen_sub _ _ _ s (a.add b) c,gen_add _ _ _ s a b]
  have i := e.2 v
  have j := f.2 v
  rw [u,norm_zero,sq,zero_mul,mul_zero] at i
  rw [w,norm_zero,sq,zero_mul,mul_zero] at j
  rw [(mul_eq_zero.mp i).resolve_left e.1.ne',(mul_eq_zero.mp j).resolve_left f.1.ne',add_zero,sub_nonpos]
  exact nonneg_of_mul_nonneg_right (by rw [h.2]; positivity) h.1

/-- Coupled tangent with initial data. -/
structure Rolls (P : Prop) (Q : Hinge G) (t : Badge J) (X : Stage G → Stage G) : Prop where
  glide : Glides S.B S.slack 0 X
  begin_eq : X 0 = rise t.fee t.tip
  along (h : P) (a z) (i : Vertex) :
    (crank S.B X 0 (rise a z) i).2 =
      ((refR i)⁻¹ ^ 2) • (aim t.wheel t.u (t.wheel (Q z) t.w) - a • t.tip)

private lemma roll (t : Badge J) (v : Stage G → Vertex → V)
    (k : ∀ i, Kick t.wheel S.B P Q i t.w (fun x => v x i))
    (n : ∀ᶠ x in 𝓝 0,
        gleam S.B x (axis G) (cord t.wheel (v x)) S.a = 0 ∧
        gleam S.B x (axis G) (cord t.wheel (v x)) S.b = 0) :
    ∃ X, S.Rolls P Q t X := by
  let L : V →L[ℝ] ℝ × LieAlg G := (innerSL ℝ t.u).prod (aim t.wheel t.u)
  let X x i := L (v x i)
  have sx : Silk X 0 := silk_pi (fun i => (k i).silk.lin L)
  have c : ∀ᶠ x in 𝓝 0, ∀ i, ContinuousAt (fun y => v y i) x :=
    eventually_all.mpr (fun i => (k i).silk.near.mono fun _ p => p.cont)
  refine ⟨X,?_,?_,?_⟩
  · refine glides (u:=axis G) (z:=fun x => cord t.wheel (v x)) (d:=fun x => drift G (v x))
      S.frame.silk S.silk_slack S.slack_nn t.u ?_ ?_ ?_ sx ?_
    · filter_upwards [c] with x h i
      exact (motor t.wheel i.2).continuous.continuousAt.comp (h i.1)
    · filter_upwards [c] with x h
      exact continuousAt_pi.mpr (fun i => ((h i).norm.pow _).prodMk_nhds continuousAt_const)
    · filter_upwards [S.falls t.g,n] with x h p
      exact h _ p.1 p.2
    · filter_upwards with y _
      exact funext fun i => (cord_velocity ..).symm
  · funext i
    unfold X
    rw [(k i).at_zero,map_smul]; rfl
  · intro h a z i
    rw [← theta_apply, ← crank_lin S.B sx]
    change crank _ (fun x => aim t.wheel t.u (v x i)) _ _ = _
    rw [crank_lin _ (k i).silk, (k i).along _ _ h,map_smul,map_sub,map_smul]
    rfl

lemma rolls [CompleteSpace V] {H K : Hinge G}
    (a : Bends S.B S.a 0 1 H) (b : Bends S.B S.b 1 2 K) (t : Badge J) :
    ∃ X, S.Rolls (gap 0 1 • H = gap 1 2 • K) (gap 0 1 • H) t X := by
  have i : (0:Vertex) ≠ 1 := by decide
  have j : (1:Vertex) ≠ 2 := by decide
  have l : Level S.B (gap 0 1 • H = gap 1 2 • K) t.w (fun _ => t.w) :=
    ⟨silk_const,rfl,fun _ _ _ => by simp⟩
  obtain ⟨u,p,e⟩ := serve (S.first.latch_lo t.wheel S.frame a i) (fun _ => rfl) l
  obtain ⟨v,q,f⟩ := serve (S.first.latch_hi t.wheel S.frame a i) (fun _ => rfl) l
  obtain ⟨w,r,g⟩ := serve (S.second.latch_hi t.wheel S.frame b j) (fun h => h)
    (q.level (S.second.latch_lo t.wheel S.frame b j) id)
  refine roll S t (fun x => ![u x,v x,w x]) ?_ ?_
  · intro k
    fin_cases k
    · exact p
    · exact q
    · exact r
  · filter_upwards [e,f,g,S.first.silk.near,S.second.silk.near] with x m n l sx sy
    rw [S.first.gleam _ S.frame i sx, S.second.gleam _ S.frame j sy,
      sub_eq_zero,sub_eq_zero]
    exact ⟨n.trans m.symm,l⟩

end Struts

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
