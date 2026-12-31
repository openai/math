module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.SensorBasic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorRaw
public import OAI.NumberTheory.Langlands.JensenTest.Sheet
import OAI.NumberTheory.Langlands.Bose.Placements

/-!
# Analytic raws

Analytic variation of the bottom sheet is preserved by the ungraded
LMS operations. Sensors with analytic readings give instances. The
connector with a constant raw on top satisfies a Jensen inequality,
pointwise for the log price.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Tensor Bose

section

variable {K Ω I : Type} [Field K] {T : Thermal K}
  {A B : Row Wires} {J : JensenTest Ω} {R : Subalgebra K (Ω → K)}

abbrev InAlg (R : Subalgebra K (Ω → K)) (v : Ω → I → K) : Prop :=
  ∀ a, (fun z => v z a) ∈ R

lemma InAlg.const (v : I → K) : InAlg R (fun _ => v) :=
  fun _ => R.algebraMap_mem _

lemma InAlg.dot [Fintype I] {v w : Ω → I → K} (hv : InAlg R v) (hw : InAlg R w) :
    (fun z => dotProduct (v z) (w z)) ∈ R := by
  have eqn : (fun z => dotProduct (v z) (w z)) = ∑ i, (fun z => v z i * w z i) := by
    ext; simp [dotProduct]
  rw [eqn]
  exact R.sum_mem (fun i _ => R.mul_mem (hv i) (hw i))

def Hol (J : JensenTest Ω) (R : Subalgebra K (Ω → K)) (x : Ω → T.Raw A) : Prop :=
  ∀ i t, J.Hol (InAlg R) (fun z => (x z).dn i t)

namespace Hol

variable {x : Ω → T.Raw A} {y : Ω → T.Raw B}

lemma const (x : T.Raw A) : Hol J R (fun _ => x) :=
  fun _ _ => .const _ InAlg.const

set_option backward.isDefEq.respectTransparency.types false in
lemma act (hx : Hol J R x) (e : A.Iso B) : Hol J R (fun z => (x z).act e) := by
  intro i t
  simp only [Thermal.Raw.act]
  apply (hx i t).map
  intro v hv a
  exact (InAlg.const _).dot hv

lemma shift (hx : Hol J R x) {c} (hc : c ∈ J.h) :
    Hol J R (fun z => (x z).shift (c z)) :=
  fun i t => (hx i t).shift (J.h.smul_mem i.s hc)

lemma mul (hx : Hol J R x) (hy : Hol J R y) :
    Hol J R (fun z => (x z).mul (y z)) := by
  intro i t
  apply (hx i t).zip (hy i t) vprod
  rintro v w hv hw ⟨a,b⟩
  exact R.mul_mem (hv a) (hw b)

lemma sum (hx : Hol J R x) (hy : Hol J R y) (h : A.Same B) :
    Hol J R (fun z => (x z).sum h (y z)) := by
  intro i t
  simp only [Thermal.Raw.sum, forkSum]
  apply JensenTest.Hol.fork
  · apply (hx i t).map
    rintro v hv (a|a)
    · exact hv a
    · exact R.zero_mem
  · apply (hy i t).map
    rintro v hv (a|a)
    · exact R.zero_mem
    · exact hv a

private lemma mul_sheet {x y : Ω → Sheet Space (I → K)}
    (hx : J.Hol (InAlg R) x) (hy : J.Hol (InAlg R) y) :
    J.Hol (InAlg R) (fun z => x z * y z) :=
  hx.zip hy (· * ·) (fun _ _ hv hw a => R.mul_mem (hv a) (hw a))

private lemma prod_sheet {ι : Type} (s : Finset ι) {x : Ω → ι → Sheet Space (I → K)}
    (hx : ∀ i, J.Hol (InAlg R) (fun z => x z i)) :
    J.Hol (InAlg R) (fun z => ∏ i ∈ s, x z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _ InAlg.const
  | @insert _ _ hi ih =>
    simp only [Finset.prod_insert hi]
    exact mul_sheet (hx _) ih

private lemma window_sheet {y : Ω → I → K} (hy : InAlg R y)
    (b : ℝ) (P : Body) (f : ℂ → ℝ) :
    J.Hol (InAlg R) (fun z => window b P f (y z)) := by
  let u : I → R := fun a => ⟨_,hy a⟩
  let eval (z : Ω) : (I → R) →+* (I → K) :=
    { toFun := fun v a => (v a).val z
      map_one' := rfl, map_zero' := rfl
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
  have eqn z : window b P f (y z) = (window b P f u).map (eval z) :=
    (map_window b P f u (eval z)).symm
  rw [funext eqn]
  have h : J.Hol (fun v => ∃ w, v = fun _ => w) (fun _ => window b P f u) :=
    .const _ (fun a => ⟨a,rfl⟩)
  apply h.map
  rintro v ⟨w,rfl⟩ a
  exact (w a).property

set_option backward.isDefEq.respectTransparency.types false in
lemma sensor [Fintype I] (L : Lab finiteKit) (P : Body) (f : I → ℂ → ℝ)
    {y : Ω → T.Tag → I → L → K} (hy : ∀ t i, InAlg R (fun z => y z t i)) :
    Hol J R (fun z => (T.sensor L P f (y z)).raw) := by
  intro i t
  simp only [Thermal.sensor, Panel.raw, Thermal.Raw.pair, tile]
  apply JensenTest.Hol.shift _ (J.const_mem _)
  apply prod_sheet
  intro j
  apply JensenTest.Hol.map
  · apply mul_sheet (.const _ InAlg.const)
    apply prod_sheet
    intro k
    exact window_sheet (hy t k) ..
  · exact fun _ hv _ => hv _

end Hol

end

theorem Hol.price [ScoreAPI] [SheetAPI]
    {Ω K : Type} [TopologicalSpace Ω] [NormedField K]
    {J : JensenTest Ω} {R : Subalgebra K (Ω → K)}
    {T : Thermal K} {A : Row Wires} {x : Ω → T.Raw A}
    (hx : Hol J R x) (h : J.AC R)
    (y : T.Raw A) (r : ℝ) (i : Index) (w : T.Sample i)
    (ab : ∀ a, (T.τ i w).abs a = ‖a‖)
    {g : Ω → ℝ} (hg : HasBound g)
    (le : ∀ z, T.price (x z) y r i w ≤ g z) :
    T.price (x J.center) y r i w ≤ J.source g := by
  have price_iff (c : EReal) (G L : ℝ) :
      c / i.s - L ≤ G ↔ c ≤ ↑(i.s * (G + L)) := by
    rw [EReal.sub_le_iff_le_add (by simp) (by simp),
      EReal.div_le_iff_le_mul (by exact_mod_cast i.s_pos) (by simp),
      EReal.coe_mul, EReal.coe_add]
  simp only [Thermal.price, price_iff] at le ⊢
  have hx' := (hx i (T.tag i w)).zip
    (.const ((y.up i (T.tag i w)).place (pt (i.s*r) 0 + ·)) InAlg.const)
    dotProduct (R := (· ∈ R)) (fun _ _ => InAlg.dot)
  simpa only [connect, Mean.const_mul, Mean.add, Mean.const] using
    h.cost (T.law i w).toLaw (T.side i w) ab hx'
      ((hg.add (.const _)).const_mul _) le

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
