module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Roller
public import OAI.NumberTheory.Langlands.EN.HeatGrade
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Roll.RollerMask
import OAI.NumberTheory.Langlands.WeightMonodromy.GlassMove
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Sample.Slot
import Mathlib.Tactic.Linarith

/-!
Proof of analytic Roller. The query supplies broad masked sensor states for
the permutation test; cut them back using harmonicity of rank from a Glass.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open ArithmeticGeometry.Langlands

open MT EN Analysis.Langlands.Square _root_.MeasureTheory Filter

variable {p : ℕ} [Fact p.Prime] {Ω : Type} {J : JensenTest Ω} {τ : Ω → ℝ}
  {R : Subalgebra (Cp p) (Ω → Cp p)}

lemma reader {A : Sample p 1} {c : Ω → A} (h : Reads R τ (fun i => A.embed (c i))) :
    ∃ g ∈ R, (∀ i, ‖g i‖ ≤ 1) ∧
      ∀ i, 0 < τ i → ‖g i - A.lift (c i)‖ ≤ Real.exp (-Real.log p) := by
  obtain ⟨f,hf,e⟩ := h
  refine ⟨_,hf,fun i => (f i).prop,fun i hi => ?_⟩
  have k := (Ball.eq_iff Nat.zero_lt_one).mp ((e i hi).trans (A.proj_lift (c i)).symm)
  change ‖(f i : Cp p) - A.lift (c i)‖ ≤ pRad p ↑(1 : ℕ) at k
  rw [pRad,Nat.cast_one,Real.rpow_def_of_pos (zero_lt_one.trans (one_lt_p p)),
      mul_neg_one] at k
  exact k

lemma perm_query {T : Thermal (Cp p)} {G : Geo finiteKit} [Bose.FreshAPI]
    (X : Input T G) (r : T.Rated) (j : JAction G J.h) (hj : X.Permute J R j)
    (hτ : J.Scale τ) (A : Sample p 1) (l : ℕ)
    {q} (hq : ∀ k : Fin l, OFit .base A (q k))
    (B : AL) (f : Ω → B →+ Stack p l A)
    (hf : ∀ x, ReadsStack R τ (fun i => Stack.map p l A.embed (f i x)))
    (e : Ω → Lab.Gate
      ((labOf (Stack p l A)).lab.prod B.lab) ((labOf (Stack p l A)).lab.prod B.lab))
    (eqn : ∀ i y x, e i (y,x) = (y + f i x, x)) :
    j.good (fun i => push (e i).symm (X.picture _ 0 (τ i • q)
      (fun _ k x => A.lift ((x.1 : Stack p l A).coeff k)))) := by
  refine hj.good hτ e (q := Nat.card A.residue) (d := Real.log p) ?_ ?_ ?_ ?_ ?_
  · exact A.stack_fresh r l B
  · intro k
    obtain ⟨_,w,b⟩ := (hq k).narrow
    exact ⟨_,w,⟨(hq k).toFrame,b⟩⟩
  · exact Real.log_pos (one_lt_p p)
  · intro k
    simpa only [depthBudget,Nat.cast_one,one_mul] using (hq k).energy rfl
  · rintro k ⟨y,x⟩
    apply reader
    simp only [eqn,← Stack.coeff_map,map_add]
    exact ReadsStack.add (ReadsStack.const _) (hf x) k

public theorem rollerProof [OpticAPI] [Bose.FreshAPI] [HeatGrade] [EmCoreTheorem] :
    RollerAPI where
  shear := by
    intro p _ T G _ _ Ω J R X r j hj τ hτ A l hw s h hh he g hg ht B f hf e eqn
    obtain ⟨gfit,ffit,le⟩ := band_fit A hh he hg ht
    have law := OpticAPI.base X r
    have glass := law.ok.out.glass_stack A l
    have ti (i) : τ i ∈ Set.Icc (0:ℝ) 1 := ⟨hτ.nonneg i,hτ.le_one i⟩
    have hb : 0 ≤ 2*h := mul_nonneg (by norm_num) hh
    obtain ⟨q,hq,ex⟩ := law.query.shell A l hw hh he
    choose z lo hi eq using (fun i => ex _ (ti i))
    obtain ⟨hx,hr⟩ := glass.rotate j gfit hτ.mem ti
    refine Roll.mask j (z := z) hx hr hb ?_ ?_ ?_ f e eqn ?_
    · intro i
      rw [← Em.c_zero]
      exact glass.nonneg (gfit.dial (ti i))
    · intro i
      refine (glass.mono (gfit.dial (ti i)) (ffit.dial (ti i)) ?_).trans (lo i)
      filter_upwards [le] with x hle
      exact mul_le_mul_of_nonneg_left hle (ti i).1
    · intro i
      exact (hi i).trans (Em.c_le_c _ _ (mul_le_of_le_one_left hb (ti i).2))
    · exact j.congr (perm_query X r j hj hτ A l (fun k => (hq k).1) B f hf e eqn)
        (fun i => congrArg (push (e i).symm) (eq i _).symm)

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
