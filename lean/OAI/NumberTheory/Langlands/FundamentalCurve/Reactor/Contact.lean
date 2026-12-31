module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.ST.SplitTests
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Jet

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


def Guard (σ : Bool) (β : ℝ) (s : State Test₂) : Prop :=
  s.h (x σ) (y σ) = β * s.g (z σ) (z σ)

structure Basin (σ : Bool) (β : ℝ) (S : Set (State Test₂)) : Prop where
  closed : IsClosed S
  graded : Graded ST.K S
  nonneg : 0 ≤ β
  guard : ∀ s ∈ S, Guard σ β s

variable {σ : Bool} {β : ℝ} {S : Set (State Test₂)} {s t : State Test₂}

private lemma dominates (j : Jet ST.K s (A σ) t) (F : Form Test₂)
    (le : ∀ U ∈ interior ST.K, F U U ≤ s.w U)
    (eq : s.w (A σ) = F (A σ) (A σ)) (V) :
    F V V ≤ t.g V V := by
  let G := t.g - F
  suffices 0 ≤ G V V from sub_nonneg.mp this
  have zero : G (A σ) (A σ) = 0 := sub_eq_zero.mpr (j.touch.trans eq)
  have c : Tendsto (fun ε : ℝ => G V V + ε * ‖V‖^2) (𝓝[>] 0) (𝓝 (G V V)) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).mul_const (‖V‖^2)).const_add (G V V)
  apply ge_of_tendsto c
  filter_upwards [self_mem_nhdsWithin] with ε he
  have ev (W : Test₂) : ∀ᶠ r : ℝ in 𝓝[>] 0,
      0 ≤ G (A σ+r • W) (A σ+r • W) + ε * (r*‖W‖)^2 := by
    have h : Tendsto (fun r : ℝ => A σ + r • W) (𝓝[>] 0) (𝓝 (A σ)) := by
      simpa using ((show Continuous (fun r : ℝ => A σ + r • W) by fun_prop).tendsto 0
        |>.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    filter_upwards [h.eventually (j.localGap ε he),
      h.eventually (isOpen_interior.mem_nhds (ST.a σ)),self_mem_nhdsWithin] with r g i hr
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr, State.r] at g
    unfold G
    rw [Form.sub_app]
    linarith [le _ i,j.w_le (A σ+r • W)]
  have gt : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,a,b⟩ := (gt.and ((ev V).and (ev (-V)))).exists
  change 0 < r at hr
  simp [zero] at a b
  exact nonneg_of_mul_nonneg_right (by linarith) (sq_pos_of_pos hr)

lemma Basin.contact (b : Basin σ β S) (hs : s ∈ S) (F : Form Test₂)
    (le : ∀ U ∈ interior ST.K, F U U ≤ s.w U)
    (eq : s.w (A σ) = F (A σ) (A σ)) :
    s.e (x σ+dummy) (y σ) ≤ F (x σ+dummy) (y σ) - β * F (z σ) (z σ) := by
  obtain ⟨t,ht,j⟩ := b.graded.jet_cl ST.cone (subset_closure hs) (ST.a σ)
  rw [b.closed.closure_eq] at ht
  have l := b.graded.legal ht
  have xy : t.g (x σ+dummy) (y σ) ≤ F (x σ+dummy) (y σ) := by
    have h := j.touch.trans eq
    rw [A, Form.add1,Form.add1 F (x σ+dummy) (y σ),
      Form.add2, Form.add2 t.g (y σ),Form.add2 F,Form.add2 F (y σ),
      t.g.sym (y σ) _,F.sym (y σ) _] at h
    linarith [dominates j F le eq (x σ+dummy),dominates j F le eq (y σ)]
  have g : β * F (z σ) (z σ) ≤ t.h (x σ+dummy) (y σ) := by
    rw [Form.add1, b.guard _ ht]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (dominates j F le eq _) b.nonneg)
      (l.h_pos ST.dum (ST.y0 _))
  have h := l.euler (ST.x0 σ) (ST.y0 σ)
  rw [State.b_eq,← A,j.exact] at h
  rw [j.e_eq]
  linarith [l.r_pos (ST.x0 σ)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
