module
public import OAI.NumberTheory.RankCircuits.MW.Cabinet.Table
public import OAI.NumberTheory.RankCircuits.Spectral.Separate
public import OAI.NumberTheory.RankCircuits.EC.Read

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Cabinet

open Square NSA Growth
open scoped Igneous

set_option synthInstance.maxSize 4096

variable (C : Cabinet)


open EC Spectral

namespace Raw

variable {E : Env} {j : Job E} {S : Type} {d n : ℕ} {r : Grid j.d → j.K}

theorem one (h : j.Ratio d 0 r) (dn : d ≤ 2*n) (x : S → Grid j.d) :
    One j x n (r ∘ x) := by
  obtain ⟨t,f,g,hf,hg,e⟩ := h
  rw [add_zero] at hf
  refine ⟨d,dn,t,below_cell.mpr ⟨_,fun _ => (e _ _ (pr_up _)).2.1,
    mem_series_of hg _,?_⟩⟩
  apply mem_series.mpr
  refine ⟨_,hf,?_⟩
  funext s
  obtain ⟨_,b,c⟩ := e (x s) _ (pr_up _)
  simp only [Pi.mul_apply,Function.comp_apply,c]
  field_simp

private theorem shear {T : Theta} {f g h : Z → ℂ} {t u v : Z}
    (a : T.Sec d t f) (b : T.Sec d u g) (c : T.Sec d v h) (y) :
    T.Sec (3*d) (t+u+v) (fun x => f (x+y)*g (x-y)*h x) := by
  refine ((((a.translate y).mul (b.translate (-y))).mul c).adjust (by ring)
    (by rw [smul_neg]; abel)).congr fun x => ?_
  rw [smul_neg,phase.neg_left,sub_eq_add_neg]
  field_simp [phase.ne_zero]


private theorem product {T : Theta} {f g h : Z → ℂ} {t u v : Z}
    (a : T.Sec d t f) (b : T.Sec d u g) (c : T.Sec d v h) (x y : S → Z) :
    (fun i => f (x i+y i)*g (x i-y i)*h (x i)*h (y i)) ∈
      series T (3*d) (t+u+v) x * series T (3*d) (t + -u + v) y := by
  refine separate_two (F:=fun x y => f (x+y)*g (x-y)*h x*h y)
    (fun y => (shear a b c y).mul_const _) (fun x => ?_) x y
  refine ((shear a b.flip c x).mul_const (h x)).congr fun y => ?_
  rw [add_comm y x,neg_sub]
  ring

theorem add {z} (h : j.Ratio d z r) (dn : 3*d ≤ 2*n) (x y : S → Grid j.d) :
    Two j x y n n (r ∘ (x+y) / ((r ∘ x)*(r ∘ y))) := by
  obtain ⟨t,f,g,hf,hg,e⟩ := h
  let u := fun i => (x i).val.up
  let v := fun i => (y i).val.up
  have ep i : pr (u i + v i) = ((x+y) i).val := by rw [map_add]; simp [u,v]
  have en i : pr (u i - v i) = ((x-y) i).val := by rw [map_sub]; simp [u,v]
  refine ⟨_,_,dn,dn,t+t+(t+z),t+ -t+(t+z),?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine below_cell.mpr ⟨_, ?_, product hg hg hf u v, ?_⟩

  · intro i
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (e _ _ (ep i)).2.1 (e _ _ (en i)).2.1)
      (e (x i) _ (pr_up _)).1) (e (y i) _ (pr_up _)).1
  · have p := product hf hg hg u v
    rw [show t+z+t+t=t+t+(t+z) by abel,
        show t+z+ -t+t=t+ -t+(t+z) by abel] at p
    convert p using 1
    funext i
    obtain ⟨_,p,a⟩ := e _ _ (ep i)
    obtain ⟨q,r,b⟩ := e (x i) (u i) (pr_up _)
    obtain ⟨s,t,c⟩ := e (y i) (v i) (pr_up _)
    simp only [Pi.mul_apply,Function.comp_apply,Pi.div_apply,map_mul,map_div₀,a,b,c]
    field_simp


end Raw

variable {E : Env}

@[internal] def Ratio (d : ℕˢ) (z : Hy Z) (f : Card E) : Prop :=
  ★[j := Igneous.job E](j.Ratio d z f)

scoped instance : SMul ℕˢ (Hy Z) := ⟨fun n z => ★(n • z)⟩

namespace Ratio

variable {d e : ℕˢ} {f g : Card E} {z w : Hy Z}

theorem mul (a : Ratio d z f) (b : Ratio e w g) : Ratio (d+e) (z+w) (f*g) := by
  standardize with a b; rw [Nat.cast_add]; exact a.mul b

theorem inv (a : Ratio d z f) : Ratio d (-z) f⁻¹ := by
  standardize with a; exact a.inv

theorem div (a : Ratio d z f) (b : Ratio e w g) : Ratio (d+e) (z-w) (f/g) := by
  standardize with a b; rw [Nat.cast_add]; exact a.div b

theorem pull (a : Ratio d z f) (n : ℕˢ) :
    Ratio (n^2*d) (n • z) (E:=E) ★(fun x => f (n • x)) := by
  standardize with a; rw [Nat.cast_mul,Nat.cast_pow]; exact a.pull_nat _

end Ratio

variable {C} {f : Card C.E} {z : Hy Z} {d n : ℕˢ}

theorem Ratio.bright (a : Ratio d z f) (x : C.Loop) : C.Bright (C.draw x f) := by
  standardize with a; exact fun _ => a.ne _

theorem Ratio.unary (a : Ratio d 0 f) (dn : d ≤ 2*n) (x : C.Loop) :
    C.Unary x n (C.draw x f) := by
  standardize with a dn; exact Raw.one a dn _

theorem Ratio.binary (a : Ratio d z f) (dn : 3*d ≤ 2*n) (x y : C.Loop) :
    C.Binary x y n n (C.draw (x+y) f / (C.draw x f * C.draw y f)) := by
  standardize with a dn; exact Raw.add a dn _ _

theorem key_ratio (t : Test E) : Ratio 2 0 (key t) := by
  standardize
  exact EC.Job.ratio_of (by rw [add_zero]; exact t.num_sec) t.den_sec t.read_ne
    (fun x => (t.eval x _ (pr_up _)).symm)
