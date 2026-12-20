module

public import OAI.NumberTheory.ShaFiniteness.FS.Board
public import OAI.NumberTheory.ShaFiniteness.Activation.Safe

/-!
# Specialization at a window

An `Eye` records the lattices (at the place of interest), bar depth,
precision for local arithmetic, and a subgroup of gates for which
locally integral action preserves the lattices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Board

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.Square (Stamp)
open Stage Obj

variable {D : Script} {W : WC D.wt} {s : Stamp}

structure Eye (P : Board D W s) where
  family : P.Bases
  v : FinPlace D.K
  depth : ℝ
  precision : ℝ
  safe : Subgroup Gate
  depth_nn : 0 ≤ depth
  precision_nn : 0 ≤ precision
  power : (P.power v precision).Sends (family v) ((family v).down depth)
  sends {A : D.Bop} : A.Valid v.2 safe → (P.hot v A).Sends (family v) (family v)

namespace Eye

variable {P : Board D W s}
variable (e : P.Eye)

abbrev lat := e.family e.v
abbrev face := P.reset e.family
abbrev bar := e.face.bar e.v e.depth
abbrev tail := e.lat.down e.depth
abbrev cls := e.lat.cls e.tail
abbrev trace := e.face.trace e.v e.depth
abbrev Valid (A : D.Bop) := A.Valid e.v.2 e.safe

open Classical in
/-- Image on the bar (junk when the lattice isn't preserved). -/
def see (A : D.Bop) : e.bar ⟶ₒ e.bar :=
  if h : (P.hot e.v A).Sends e.lat e.lat then (P.hot e.v A).win h (h.down _) else 0

variable {A B : D.Bop}

theorem see_cls (h : e.Valid A) (x) :
    e.see A (e.cls x) = e.cls ⟨_,e.sends h x.2⟩ := by
  rw [see, dite_eq_left (e.sends h)]
  exact Tower.Hom.win_cls ..

theorem ext_cls {f g : e.bar ⟶ₒ e.bar}
    (h : ∀ x, f (e.cls x) = g (e.cls x)) : f = g := by
  ext y
  obtain ⟨x,rfl⟩ := e.lat.cls_surj e.tail y
  exact h x

variable [W.Sound]

theorem see_mul (a : e.Valid A) (b : e.Valid B) :
    e.see (A*B) = e.see A * e.see B := by
  apply e.ext_cls
  intro x
  rw [e.see_cls (a.mul b), Hom.mul_apply, e.see_cls b, e.see_cls a]
  apply congrArg e.cls
  apply Subtype.ext
  change P.hot e.v (A*B) x = _
  rw [P.hot_mul a.rat b.rat]
  rfl

theorem see_sub (a : e.Valid A) (b : e.Valid B) :
    e.see (A-B) = e.see A - e.see B := by
  apply e.ext_cls
  intro x
  rw [e.see_cls (a.sub b), Hom.sub_apply, e.see_cls b, e.see_cls a, ← map_sub]
  apply congrArg e.cls
  apply Subtype.ext
  change P.hot e.v (A-B) x = _
  rw [P.hot_sub _ a.rat b.rat]
  rfl

theorem see_add (a : e.Valid A) (b : e.Valid B) :
    e.see (A+B) = e.see A + e.see B := by
  rw [← sub_eq_iff_eq_add, ← e.see_sub (a.add b) b, add_sub_cancel_right]

@[simp] theorem see_one : e.see 1 = 1 := by
  apply e.ext_cls
  intro x
  rw [e.see_cls .one, Hom.one_apply]
  apply congrArg e.cls
  apply Subtype.ext
  change P.hot e.v 1 x = _
  rw [P.hot_one]
  rfl

@[simp] theorem see_zero : e.see 0 = 0 := by simpa using e.see_sub .one .one

theorem see_sum {ι : Type*} (I : Finset ι) {f : ι → D.Bop}
    (h : ∀ i ∈ I, e.Valid (f i)) :
    e.see (∑ i ∈ I, f i) = ∑ i ∈ I, e.see (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      e.see_add h.1 (.sum _ h.2), ih h.2]

theorem see_commute (a : e.Valid A) (b : e.Valid B) (h : Commute A B) :
    Commute (e.see A) (e.see B) := by
  unfold Commute SemiconjBy
  rw [← e.see_mul a b, ← e.see_mul b a, h.eq]

theorem see_eq_zero (a : e.Valid A) (h : A.DivAt e.v.2 e.precision) :
    e.see A = 0 := by
  apply e.ext_cls
  intro x
  rw [e.see_cls a, Hom.zero_apply]
  apply (e.lat.cls_eq_zero ..).mpr
  let Q := D.lift (D.pow e.v.1 (-e.precision)) * A
  have b : e.Valid Q := a.scale h
  have H : P.hot e.v A = P.power e.v e.precision * P.hot e.v Q := by
    unfold Board.power
    rw [← P.hot_mul (D.rat_lift (D.rat_pow ..)) b.rat]
    unfold Q
    rw [← mul_assoc, ← map_mul, ← D.pow_add]
    simp [D.pow_zero]
  change P.hot e.v A x ∈ e.tail
  rw [H]
  exact e.power (e.sends b x.prop)

theorem see_congr (a : e.Valid A) (b : e.Valid B)
    (h : (A-B).DivAt e.v.2 e.precision) :
    e.see A = e.see B := by
  rw [← sub_eq_zero, ← e.see_sub a b, e.see_eq_zero (a.sub b) h]

theorem len_trace (X) : len (e.trace X) = e.depth * len X := by
  have h : (P.red e.v X).rank = len X := (P.can 0).rank_red _ _
  change len ((P.red e.v X).cut e.lat (e.lat.down _)) = _
  rw [Tower.Sub.len_cut_down _ _ e.depth_nn, W.unit, one_mul, h, mul_comm]

theorem trace_top : e.trace ⊤ = ⊤ := by
  change (P.red e.v ⊤).cut _ _ = _
  have h : P.red e.v ⊤ = ⊤ := (P.can 0).red_top _
  rw [h, Tower.Sub.cut_top]

theorem map_trace_le (a : e.Valid A) {X Y}
    (h : (P.act A).map X ≤ Y) :
    (e.see A).map (e.trace X) ≤ e.trace Y := by
  intro _ hz
  obtain ⟨t,ht,rfl⟩ := Hom.mem_map.mp hz
  obtain ⟨x,hx,rfl⟩ := Tower.Sub.mem_cut.mp ht
  exact Tower.Sub.mem_cut.mpr
    ⟨⟨_, e.sends a x.2⟩, P.carries e.v a.rat h hx, (e.see_cls a x).symm⟩

theorem map_trace (a : e.Valid A) (h : Function.Bijective (e.see A)) (X) :
    (e.see A).map (e.trace X) = e.trace ((P.act A).map X) := by
  have le := e.map_trace_le a (X := X) le_rfl
  refine eq_of_len_eq le ((len_mono le).antisymm ?_)
  rw [Hom.len_map_of_injective h.1, e.len_trace, e.len_trace]
  exact mul_le_mul_of_nonneg_left ((P.act A).len_map_le X) e.depth_nn

theorem len_range_le (a : e.Valid A) :
    len (e.see A).range ≤ e.depth * len (P.act A).range := by
  rw [← e.len_trace]
  apply len_mono
  have h := e.map_trace_le a (X := ⊤) le_rfl
  rwa [e.trace_top] at h

end Eye
end OAI.NumberTheory.ShaFiniteness.Board
