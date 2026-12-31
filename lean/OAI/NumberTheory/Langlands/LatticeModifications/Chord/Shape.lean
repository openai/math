module

public import OAI.NumberTheory.Langlands.DG.Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # A conilpotent shape modelling arbitrarily fine successive subdivision -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

open DG

/-- Parameter interval. -/
abbrev I := ↥(Set.Icc (0 : ℚ) 1)

def mid (i j : I) : I :=
  ⟨(i.1+j.1)/2,by
    constructor
    · linarith [i.2.1,j.2.1]
    · linarith [i.2.2,j.2.2]⟩

theorem left {i j} (h : i < j) : i < mid i j := by
  change i.val < (i.val+j.val)/2
  linarith [show i.val < j.val from h]

theorem right {i j} (h : i < j) : mid i j < j := by
  change (i.val+j.val)/2 < j.val
  linarith [show i.val < j.val from h]

-- Modelled on DG.Quiver.
inductive Cell : I → I → Type
  | pt (i) : Cell i i
  | arrow {i j} : i < j → Cell i j
  | rel {i j} : i < j → Cell i j

def Cell.degree : {i j : I} → Cell i j → ℤ
  | _, _, .pt _ => 0
  | _, _, .arrow _ => -1
  | _, _, .rel _ => -2

abbrev line {i j} (c : Cell i j) := Gr.pure c.degree ℚ

def free (i j : I) : Gr := Gr.coproduct (@line i j)

variable {i j : I}

def cell (c : Cell i j) : free i j := Gr.inj line c (1 : ℚ)

theorem deg_cell (c : Cell i j) : Deg c.degree (cell c) :=
  Gr.inj_deg line c (x := (1 : ℚ)) rfl

section Linear
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def lift (f : Cell i j → V) : free i j →ₗ[ℚ] V :=
  Gr.desc (G := line) fun c => LinearMap.toSpanSingleton ℚ V (f c)

@[simp] theorem lift_cell (f : Cell i j → V) (c : Cell i j) :
    lift f (cell c) = f c :=
  (Gr.desc_inj (G := line) (fun d => LinearMap.toSpanSingleton ℚ V (f d)) c _).trans
    (one_smul ℚ _)

@[elab_as_elim] theorem induction {i j : I}
    {motive : free i j → Prop} (x : free i j) (zero : motive 0)
    (onCell : ∀ c, motive (cell c))
    (smul : ∀ (r : ℚ) y, motive y → motive (r • y))
    (add : ∀ y z, motive y → motive z → motive (y + z)) : motive x := by
  refine Gr.coproduct_induction (G := line) (motive := motive) x zero ?_ add
  intro c y
  let r : ℚ := y
  have h : Gr.inj line c y = (r • cell c : free _ _) :=
    (congrArg (Gr.inj line c) (mul_one r).symm).trans
      (map_smul (Gr.inj line c) r (1 : ℚ))
  exact h.symm ▸ smul r _ (onCell c)

theorem agree (f g : free i j →ₗ[ℚ] V)
    (h : ∀ c, f (cell c) = g (cell c)) (x : free i j) : f x = g x := by
  induction x using induction with
  | zero => rw [map_zero, map_zero]
  | onCell => apply h
  | smul _ _ ih => rw [map_smul, map_smul, ih]
  | add _ _ ih k => rw [map_add, map_add, ih, k]

end Linear

theorem ofDeg {V : Gr} {n} (f : free i j →ₗ[ℚ] V)
    (h : ∀ c, Deg (n + c.degree) (f (cell c))) : OfDeg n f := by
  rw [ofDeg_iff]
  refine agree (V.wt ∘ₗ f) ((n : ℚ) • f + f ∘ₗ (free i j).wt) ?_
  intro c
  rw [LinearMap.comp_apply, h, LinearMap.add_apply, LinearMap.comp_apply, deg_cell,
    map_smul, Int.cast_add, add_smul]
  rfl
def boundary : Cell i j → free i j
  | .pt _ => 0
  | .arrow _ => 0
  | .rel h => cell (.arrow h)

abbrev edge (i j : I) : Ch where
  toGr := free i j
  d := lift boundary
  d_deg {n _} h := by
    rw [add_comm n]
    refine ofDeg _ (fun c => ?_) h
    rw [lift_cell]
    cases c
    · exact Deg.zero ..
    · exact Deg.zero ..
    · exact deg_cell (.arrow _)
  dd := agree (lift (@boundary i j) ∘ₗ lift boundary) 0 (fun c => by
    rw [LinearMap.comp_apply,lift_cell]
    cases c <;> simp [boundary])

abbrev point (i) : edge i i := cell (.pt i)
abbrev a (h : i < j) : edge i j := cell (.arrow h)
abbrev r (h : i < j) : edge i j := cell (.rel h)

theorem deg_point (i) : Deg 0 (point i) := deg_cell (.pt i)
theorem deg_a (h : i < j) : Deg (-1) (a h) := deg_cell (.arrow h)
theorem deg_r (h : i < j) : Deg (-2) (r h) := deg_cell (.rel h)
theorem d_point (i) : (edge i i).d (point i) = 0 := lift_cell boundary (.pt i)
theorem d_a (h : i < j) : (edge i j).d (a h) = 0 := lift_cell boundary (.arrow h)
theorem d_r (h : i < j) : (edge i j).d (r h) = a h := lift_cell boundary (.rel h)

def Cell.eps : Cell i j → ℚ
  | .pt _ => 1
  | .arrow _ => 0
  | .rel _ => 0

def duo (i j) := Ch.duo (fun k => edge k j) (edge i)

def pair {k} : edge k j →ₗ[ℚ] edge i k →ₗ[ℚ] duo i j :=
  Ch.joinDuo (fun k => edge k j) (edge i) k

theorem dg {k p q} {x : edge k j} {y : edge i k} (hx : Deg p x) (hy : Deg q y) :
    Deg (p+q) (pair x y) := Gr.deg_joinDuo k hx hy

theorem dp {k p} {x : edge k j} (hx : Deg p x) (y : edge i k) :
    (duo i j).d (pair x y) =
      pair ((edge k j).d x) y + sign p • pair x ((edge i k).d y) :=
  Ch.d_joinDuo _ _ k hx y

def delta : {i j : I} → Cell i j → duo i j
  | _, _, .pt i => pair (point i) (point i)
  | _, _, .arrow h => pair (point _) (a h) + pair (a h) (point _)
  | _, _, .rel h => pair (point _) (r h) + pair (r h) (point _) +
      pair (a (right h)) (a (left h))

theorem deg_delta (c : Cell i j) : Deg c.degree (delta c) := by
  cases c <;> rw [delta,Cell.degree]
  · exact (dg (deg_point i) (deg_point i) : _)
  · rename_i h
    refine Deg.add ?_ ?_
    · exact (dg (deg_point j) (deg_a h) : _)
    · exact (dg (deg_a h) (deg_point i) : _)
  · rename_i h
    refine Deg.add (Deg.add ?_ ?_) ?_
    · exact (dg (deg_point j) (deg_r h) : _)
    · exact (dg (deg_r h) (deg_point i) : _)
    · exact (dg (deg_a (right h)) (deg_a (left h)) : _)


abbrev pre : PreShape where
  Obj := I
  edge := edge
  point := point
  eps := lift Cell.eps
  delta {i j} := {
    val := lift delta
    deg := by
      intro n x hx
      rw [← zero_add n]
      refine ofDeg _ (fun c => ?_) hx
      erw [lift_cell,zero_add]
      exact deg_delta _
    d := agree ((duo i j).d ∘ₗ lift delta) (lift delta ∘ₗ lift boundary) (fun c => by
      rw [LinearMap.comp_apply,lift_cell,LinearMap.comp_apply,lift_cell]
      cases c
      · rw [delta,dp (deg_point i),d_point,map_zero,map_zero,smul_zero,add_zero,
          LinearMap.zero_apply,boundary,map_zero]
      · rename_i h
        rw [delta,map_add,dp (deg_point j),dp (deg_a h),d_point,d_point,d_a,
          map_zero,map_zero,map_zero,map_zero,LinearMap.zero_apply,LinearMap.zero_apply,
          smul_zero,smul_zero,add_zero,add_zero,boundary,map_zero]
      · rename_i h
        rw [boundary,lift_cell,delta,delta,map_add,map_add,dp (deg_point j),
          dp (deg_r h),dp (deg_a (right h)),d_point,d_point,d_r,d_a,d_a,
          map_zero,map_zero,map_zero,map_zero,LinearMap.zero_apply,LinearMap.zero_apply,
          smul_zero,smul_zero,sign_zero,one_smul,zero_add,add_zero,add_zero,add_zero])
  }


theorem δ_point (i) : pre.delta (point i) = pre.join (point i) (point i) :=
  lift_cell delta (.pt i)
theorem δ_a (h : i < j) :
    pre.delta (a h) = pre.join (point _) (a h) + pre.join (a h) (point _) :=
  lift_cell delta (.arrow h)
theorem δ_r (h : i < j) :
    pre.delta (r h) = pre.join (point _) (r h) + pre.join (r h) (point _) +
      pre.join (a (right h)) (a (left h)) :=
  lift_cell delta (.rel h)

theorem eps_cell (c : Cell i j) : pre.eps (cell c) = c.eps := lift_cell Cell.eps c

theorem arrow (h : i < j) : pre.Arrow (a h) :=
  ⟨deg_a h,d_a h,eps_cell (.arrow h),δ_a h⟩

private theorem shuffle {V : Type} [AddCommGroup V] (a b c d e f : V) :
    a + (b+c+d) + (e+f) = a+b+e+c+(f+d) := by abel

theorem coassoc : pre.Coassoc := by
  intro i j V _ _ u v g h hu hv gh
  refine agree (u ∘ₗ pre.delta.val) (v ∘ₗ pre.delta.val) (fun c => ?_)
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  cases c with
  | pt => change u (pre.delta (point i)) = _; rw [δ_point,hu,hv,δ_point,gh]
  | arrow e =>
    change u (pre.delta (a e)) = v (pre.delta (a e))
    rw [δ_a,map_add,map_add,hu,hu,hv,hv,δ_point,δ_point,δ_a,map_add,
      LinearMap.add_apply,map_add,gh,gh,gh,add_assoc]
  | rel e =>
    change u (pre.delta (r e)) = v (pre.delta (r e))
    rw [δ_r,map_add,map_add,map_add,map_add,hu,hu,hu,hv,hv,hv,δ_point,δ_point,δ_r,
      δ_a,δ_a]
    rw [map_add,LinearMap.add_apply,map_add,LinearMap.add_apply,map_add,LinearMap.add_apply,
      map_add,map_add,map_add]
    rw [gh,gh,gh,gh,gh,gh]
    exact shuffle _ _ _ _ _ _

theorem eps_off (h : i ≠ j) (x : pre.edge i j) : pre.eps x = 0 :=
  agree _ 0 (fun c => by rw [eps_cell]; cases c; contradiction; rfl; rfl) x

theorem eps_deg {n : ℤ} (h : n ≠ 0) {x : pre.edge i j} (hx : Deg n x) :
    pre.eps x = 0 := by
  have w := agree (pre.eps ∘ₗ (free i j).wt) 0 (fun c => by
    rw [LinearMap.comp_apply,deg_cell,map_smul,eps_cell,LinearMap.zero_apply]
    cases c
    · rw [Cell.degree,Int.cast_zero,zero_smul]
    · rw [Cell.eps,smul_zero]
    · rw [Cell.eps,smul_zero]) x
  rw [LinearMap.comp_apply,hx,map_smul,smul_eq_mul] at w
  exact (mul_eq_zero.mp w).resolve_left (by exact_mod_cast h)

theorem eps_d (x : pre.edge i j) : pre.eps ((pre.edge i j).d x) = 0 :=
  agree (pre.eps ∘ₗ lift boundary) 0 (fun c => by
    rw [LinearMap.comp_apply,lift_cell,LinearMap.zero_apply]
    cases c <;> simp [boundary,Cell.eps]) x

theorem diagonal (x : pre.edge i i) : x = pre.eps x • point i :=
  agree LinearMap.id (pre.eps.smulRight (point i)) (fun c => by
    rw [LinearMap.smulRight_apply,eps_cell]
    obtain rfl : c = Cell.pt i := by cases c; rfl; exact (lt_irrefl _ ‹_›).elim; exact (lt_irrefl _ ‹_›).elim
    rw [Cell.eps,one_smul]
    rfl) x

theorem conil : pre.Conil := by
  intro S h i j x hx
  by_cases e : i = j
  · subst j
    rw [diagonal x,hx,zero_smul]
    exact zero_mem _

  have ha {i j} (t : i < j) : a t ∈ S i j := by
    refine h _ _ _ _ (arrow t).deg (arrow t).eps ?_
    rw [PreShape.reduced,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.flip_apply,
      (arrow t).delta,add_sub_cancel_left,sub_self]
    exact zero_mem _
  clear hx
  induction x using induction with
  | zero => exact zero_mem _
  | smul => exact Submodule.smul_mem _ _ ‹_›
  | add => exact add_mem ‹_› ‹_›
  | onCell c =>
    cases c with
    | pt => contradiction
    | arrow t => exact ha _
    | rel t =>
      refine h _ _ _ (r t) (deg_r t) (eps_cell (.rel t)) ?_
      change pre.delta (r t) - pre.join (point _) (r t) -
        pre.join (r t) (point _) ∈ pre.reducedSpan _ _ _
      rw [δ_r,add_assoc,add_sub_cancel_left,add_sub_cancel_left]
      exact Submodule.subset_span ⟨_, _,ha _,_,ha _,_,_,deg_a _,deg_a _,
        (arrow _).eps,(arrow _).eps,rfl⟩

/-- Chord shape: an arrow per rational subinterval of the unit interval,
and a homotopy witnessing composition from its two halves. -/
abbrev shape : Shape where
  toPreShape := pre
  deg_point := deg_point
  d_point := d_point
  eps_point i := eps_cell (.pt i)
  delta_point := δ_point
  eps_off := eps_off
  eps_deg := eps_deg
  eps_d := eps_d
  coassoc := coassoc
  conil := conil
  marked _ := False
  arrow := False.elim

end OAI.NumberTheory.Langlands.LatticeModifications.Chord
