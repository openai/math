module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Ink
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Day

/-!
# Printed lots

Reflection, support separation and joint aperture.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}


namespace Watermark
open Ordnance

structure Flow (A : Ordnance S) : Prop where
  keys : Keys S
  armed : A.Armed
  lights : ∃ (F : FieldOver R.toGround) (C : Scene S F), ∃ t, A.Active C t

namespace Flow

variable (q : Flow A)
variable {w : Rate S} {X : A.Rig} {d e : VDivR X.farm.param}
    {b c : Basin A.D S} {F} {C : Scene S F} {t : unitBall F.K}

lemma reflects (act : A.Active C t) (h : Printed w X d b) (v : X.farm.param.Touch)
    (n : v.eval d ≠ 0) :
    (fun a => A.depth * v.eval a) ∈
      closure { f | ∃ (x : C.Strings), ∃ i, f = ⇑(X.M.read X.r t x i) } := by
  obtain ⟨_,_,u,p⟩ := h.1
  exact (u _ le_rfl).2.reflect act v (by_contra fun k => n (p.vanish v k))

include q

set_option backward.isDefEq.respectTransparency.types false in
lemma reflects_many {I : Type*} {d : I → VDivR X.farm.param} {b : I → Basin A.D S}
    (h : ∀ i, Printed w X (d i) (b i))
    {P : (I → ℝ) → Prop} (c : IsClosed { f | P f }) (z : P 0)
    (g : ∀ {F} {C : Scene S F} {t}, A.Active C t →
      ∀ (x : C.Strings) j, P (fun i => (b i).stoneHeight x j))
    (v : X.farm.param.Touch) : P (fun i => A.depth * v.eval (d i)) := by
  by_cases e : ∀ i, v.eval (d i) = 0
  · simp only [e,mul_zero]
    exact z
  obtain ⟨_,n⟩ := not_forall.mp e
  obtain ⟨_,_,_,act⟩ := q.lights
  refine closure_minimal ?_ (c.preimage (continuous_pi fun i => continuous_apply (d i)))
    (reflects act (h _) v n)
  rintro _ ⟨x,j,rfl⟩
  simpa only [Set.mem_preimage, Set.mem_ofPred_eq, (h _).read q.keys act] using! g act x j

lemma bounds (h : Printed w X d b) (v : X.farm.param.Touch) :
    A.depth * v.eval d ∈ Set.Icc 0 b.cap := by
  by_cases e : v.eval d = 0
  · rw [e,mul_zero]; exact ⟨le_rfl,h.valid.cap_pos.le⟩
  obtain ⟨_,_,_,act⟩ := q.lights
  refine closure_minimal ?_ (isClosed_Icc.preimage (continuous_apply d)) (reflects act h v e)
  rintro _ ⟨x,j,rfl⟩
  rw [Set.mem_preimage,h.read q.keys act]
  exact ⟨h.valid.stoneHeight_nonneg ..,h.valid.stoneHeight_le ..⟩

lemma apart (h : Printed w X d b) (k : Printed w X e c) (s : Separate b c) :
    Disjoint (X.farm.supp d) (X.farm.supp e) := by
  obtain ⟨_,_,_,act⟩ := q.lights
  have day := q.armed.day_pump X
  refine Set.disjoint_left.mpr fun {x} a g => ?_
  obtain ⟨v,hv⟩ := day.center x
  rw [day.mem_supp_iff hv h.eff] at a
  rw [day.mem_supp_iff hv k.eff] at g
  have cl : IsClosed { f : VDivR X.farm.param → ℝ | f d * f e = 0 } :=
    isClosed_eq ((continuous_apply d).mul (continuous_apply e)) continuous_const
  refine (mul_pos (mul_pos A.positive a) (mul_pos A.positive g)).ne'
    (closure_minimal ?_ cl (reflects act h v a.ne'))
  rintro _ ⟨y,j,rfl⟩
  rw [Set.mem_ofPred_eq,h.read q.keys act,k.read q.keys act,mul_eq_zero]
  exact split h.valid k.valid s y j

lemma zone {I : Type*} [Fintype I] {d : I → VDivR X.farm.param} {b : I → Basin A.D S}
    (h : ∀ i, Printed w X (d i) (b i))
    (s : Pairwise fun i j => Separate (b i) (b j))
    {y} (ye : ∀ i, (b i).y = y) {f : I → ℝ} (nn : ∀ i, 0 ≤ f i)
    (bd : ∀ i j k, f i ≤ w.val y * (b i).w j k) :
    X.farm.hrz S.principal - X.farm.cl (∑ i, f i • d i) ∈ X.farm.special.gd.weak := by
  cases isEmpty_or_nonempty I with
  | inl _ =>
    simpa using q.armed.width X S.valid_principal
  | inr p =>
    cases isEmpty_or_nonempty (Spots S)
    · have z : S.principal = 0 := by
        funext i
        exact isEmptyElim (⟨i.1,(S.profile i.1).outIdx i.2⟩ : Spots S)
      rw [z,map_zero,zero_sub,map_sum,← Finset.sum_neg_distrib]
      refine sum_mem fun i _ => ?_
      obtain ⟨r,hr,a⟩ := (h i).2
      have m := X.farm.special.gd.weak.smul_mem (div_nonneg (nn i) hr.le) a
      rw [map_smul]
      rwa [z,map_zero,zero_sub,smul_neg,smul_smul,div_mul_cancel₀ _ hr.ne'] at m
    obtain ⟨_,_,_,act⟩ := q.lights
    obtain ⟨g,rfl⟩ := Badge.coast_surjective y
    have t i := (h i).through (ye i).symm
    obtain ⟨i⟩ := p
    have sp := (t i).1
    rw [ye] at sp
    refine sp.zone act _ (.sum fun i _ => (t i).2.smul (nn i)) fun x j => ?_
    simp only [map_sum,map_smul,(h _).read q.keys act,smul_eq_mul]
    exact sum_sloped (fun i => (h i).valid) (fun i => (h i).mild) s ye (w.pos _) bd x j

end Flow
end Watermark

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
