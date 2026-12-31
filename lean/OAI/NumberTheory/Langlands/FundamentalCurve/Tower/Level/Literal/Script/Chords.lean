module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Script
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Marking

/-!
# Choosing a script close to a tensor
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Script

open Analysis.Langlands

public section

variable {D D' E F : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma map_tensor (f : Script D) (i : D → D') (v : D' → E) :
    (f.map i).tensor v = f.tensor (v ∘ i) := total_map ..

lemma send_tensor (f : Script D) (v : D → E) (j : E →L[ℝ] F) :
    PSquare.map j (f.tensor v) = f.tensor (j ∘ v) := by
  simp only [tensor,total,map_sub,map_list_sum,List.map_map,
    Function.comp_def,map_nsmul,PSquare.map_sq]

lemma cont_tensor (f : Script D) : Continuous (f.tensor (S := E)) := by
  have c (l : List D) : Continuous (fun v : D → E =>
      (l.map (fun i => 2 • PSquare.sq ℝ (v i))).sum) := by
    induction l with
    | nil => exact continuous_const
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (((PSquare.continuous_sq ℝ).comp (continuous_apply i)).const_smul 2).add ih
  exact (c _).sub (c _)

lemma density (t : PSquare ℝ E) :
    t ∈ closure {x | ∃ (D : Type) (_ : Fintype D) (f : Script D) (v : D → E), x = f.tensor v} := by
  induction t using PSquare.induction_on with
  | closed => exact isClosed_closure
  | mul x y =>
    let a := (2:ℝ)⁻¹ • x
    let b := (4:ℝ)⁻¹ • y
    refine subset_closure ⟨Bool, inferInstance, ⟨[true],[false]⟩,
      fun i => if i then b+a else b-a, ?_⟩
    simp only [tensor,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,ite_true,Bool.false_eq_true,ite_false]
    rw [← smul_sub,PSquare.sq_sub_sq,
      show b+a-(b-a) = x from by unfold a; module,
      show b+a+(b-a) = (2:ℝ)⁻¹ • y from by unfold b; module, map_smul]
    module
  | add _ _ ha hb =>
    apply map_mem_closure₂ (f := (·+·)) continuous_add ha hb
    rintro _ ⟨D,_,f,v,rfl⟩ _ ⟨D',_,g,w,rfl⟩
    let p := f.map (Sum.inl : D → D ⊕ D')
    let q := g.map (Sum.inr : D' → D ⊕ D')
    refine ⟨_,inferInstance,⟨p.plus ++ q.plus,p.minus ++ q.minus⟩,Sum.elim v w,?_⟩
    trans p.tensor (Sum.elim v w) + q.tensor (Sum.elim v w)
    · unfold p q; rw [map_tensor,map_tensor]; rfl
    · simp only [tensor,total,List.map_append,List.sum_append]
      abel

open Pairing Forms HeckeLFunctions
variable {k : Type} [Field k] [Points k] {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}

lemma chooseScript (m : Marking K b) (t : K.T n) {ε : ℝ} (he : 0 < ε) :
    ∃ (D : Type) (_ : Fintype D) (f : Script D) (v : D → K.V n) (δ : ℝ),
      0 < δ ∧ ∀ w : D → Legs n m.E,
        (∀ j i, dist (w j i) (m.embed (v j i)) ≤ δ) →
        dist (f.tensor w) (m.goal t) < ε := by
  let U := Metric.ball (m.goal t) ε
  obtain ⟨_, ht, D, _, f, v, rfl⟩ :=
    mem_closure_iff.mp (density t) (m.goal ⁻¹' U)
      (Metric.isOpen_ball.preimage m.goal.continuous) (Metric.mem_ball_self he)
  let g (w : D → Fin n → m.E) := f.tensor (fun j => WithLp.toLp 2 (w j))
  have c : Continuous g :=
    f.cont_tensor.comp (continuous_pi fun j =>
      (PiLp.continuous_toLp _ _).comp (continuous_apply j))
  let x (j i) := m.embed (v j i)
  have hx : g x ∈ U := by
    change f.tensor (m.vector ∘ v) ∈ U
    rw [← send_tensor]
    exact ht
  obtain ⟨δ,hd,h⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage c) x hx
  refine ⟨D,inferInstance,f,v,δ/2,half_pos hd,fun w hw => ?_⟩
  apply h (a := fun j i => w j i)

  rw [Metric.mem_ball,dist_pi_lt_iff hd]
  exact fun j => (dist_pi_lt_iff hd).mpr fun i => (hw j i).trans_lt (half_lt_self hd)

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Script
