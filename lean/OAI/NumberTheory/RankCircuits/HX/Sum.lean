/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.DescPi

/-!
# Element sums
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y Z : C.Obj}

variable {I : NSA.Obj.{0}}

def Obj.El.sum [s.q.Small I] (x : I → X.El s) : X.El s :=
  have := s.small I
  Hom.codiag I X (pi x)

scoped notation3 "∑ₑ " (...) ", " r:67:(scoped f => Obj.El.sum f) => r

namespace Obj.El

@[legal] theorem legal_sum : Legal (@sum G kx C s) := by unfold sum; legal

variable [s.q.Small I] {x y : I → X.El s}

@[simp] theorem sum_eval [G.Small I] (x : (Πₕ _ : I, X).El s) :
    (∑ₑ i, x.eval i) = Hom.codiag I X x := by simp [sum]

theorem sum_congr (h : ∀ i, x i = y i) : (∑ₑ i, x i) = ∑ₑ i, y i :=
  congrArg sum (funext h)

@[simp] theorem sum_zero : (∑ₑ _ : I, (0 : X.El s)) = 0 := by simp [sum]

theorem sum_add (hx : Legal x := by legal) (hy : Legal y := by legal) :
    (∑ₑ i, (x i + y i)) = (∑ₑ i, x i) + ∑ₑ i, y i := by
  have := s.small I
  simp only [sum, ← Hom.apply_add]
  exact congrArg _ (pi_ext (by simp (disch := licit)))


theorem sum_neg (hx : Legal x := by legal) :
    (∑ₑ i, -x i) = -(∑ₑ i, x i) := by
  have := s.small I
  simp only [sum, ← Hom.apply_neg]
  exact congrArg _ (pi_ext (by simp (disch := licit)))

theorem sum_sub (hx : Legal x := by legal) (hy : Legal y := by legal) :
    (∑ₑ i, (x i - y i)) = (∑ₑ i, x i) - ∑ₑ i, y i := by
  simp (disch := licit) [sub_eq_add_neg,sum_add,sum_neg]

theorem sum_eq_single (i : I) (h : ∀ j, j ≠ i → x j = 0) :
    (∑ₑ j, x j) = x i := by
  have := s.small I
  simp only [sum]
  have k : pi x = Hom.single (fun _ => X) i (x i) := by
    apply pi_eq
    intro j
    by_cases hj : j = i
    · subst j; rw [Hom.eval_single_self]
    · rw [Hom.eval_single_of_ne hj,h j hj]
  rw [k,Hom.codiag_single]

@[simp] theorem sum_ite_eq [DecidableEq I] (i : I) (f : I → X.El s) :
    (∑ₑ j, if j = i then f j else 0) = f i := by
  rw [sum_eq_single i (by simp +contextual),ite_eq_left rfl]


@[simp] theorem sum_ite_eq' [DecidableEq I] (i : I) (f : I → X.El s) :
    (∑ₑ j, if i = j then f j else 0) = f i := by
  rw [sum_eq_single i (by intro j h; simp [Ne.symm h]),ite_eq_left rfl]

theorem sum_view {p : I → C.Pin s X.wire} {k : ∀ i, p i ∈ₕ X.num}
    (hp : Legal p := by legal) :
    (∑ₑ i, X.view (p i) (k i)) = X.view (∑ₚ i, p i) (Zone.sum_mem k hp) := by
  have := s.small I
  simp only [sum]
  rw [pi_view p k]
  simp [Hom.codiag, Pin.sum]

@[simp] theorem fst_sum {z : I → (X ×ₕ Y).El s} (hz : Legal z := by legal) :
    (∑ₑ i, z i).fst = ∑ₑ i, (z i).fst := by
  obtain ⟨p,hp,k,rfl⟩ := lift_view hz
  simp (disch := licit) [sum_view]

@[simp] theorem snd_sum {z : I → (X ×ₕ Y).El s} (hz : Legal z := by legal) :
    (∑ₑ i, z i).snd = ∑ₑ i, (z i).snd := by
  obtain ⟨p,hp,k,rfl⟩ := lift_view hz
  simp (disch := licit) [sum_view]


theorem sum_pair {y : I → Y.El s}
    (hx : Legal x := by legal) (hy : Legal y := by legal) :
    (∑ₑ i, (x i).pair (y i)) = (∑ₑ i, x i).pair (∑ₑ i, y i) := by
  ext <;> simp (disch := licit)

end Obj.El

variable [s.q.Small I]

namespace Obj.Sub

theorem sum_mem (U : X.Sub) {x : I → X.El s} (h : ∀ i, x i ∈ₕ U)
    (hx : Legal x := by legal) :
    (∑ₑ i, x i) ∈ₕ U := by
  obtain ⟨p,hp,k,rfl⟩ := lift_view hx
  rw [El.sum_view, view_mem]
  exact Zone.sum_mem (by simpa using h)

end Obj.Sub

theorem Hom.apply_sum (f : X ⟶ₕ Y) {x : I → X.El s}
    (hx : Legal x := by legal) :
    f (∑ₑ i, x i) = ∑ₑ i, f (x i) := by
  have h (i : I) : (x i).pair (f (x i)) ∈ₕ f.graph := by simp
  simpa (disch := licit) using f.graph.sum_mem h

namespace Obj.El
variable {J : NSA.Obj.{0}}

@[simp] theorem eval_sum [G.Small J] {A : J → C.Obj} {x : I → (Πₕ j, A j).El s}
    {j : J} (hx : Legal x := by legal) :
    (∑ₑ i, x i).eval j = ∑ₑ i, (x i).eval j :=
  Hom.apply_sum _ hx


theorem sum_comm [s.q.Small J] {x : I → J → X.El s} (hx : Legal x := by legal) :
    (∑ₑ i, ∑ₑ j, x i j) = ∑ₑ j, ∑ₑ i, x i j := by
  have := s.small J
  calc
    _ = Hom.codiag J X (∑ₑ i, pi (x i)) := (Hom.apply_sum _).symm
    _ = _ := by rw [← sum_eval]; simp (disch := licit)

variable [G.Small I] {A : I → C.Obj}

@[simp] theorem sum_single {x : ∀ i, (A i).El s}
    (hA : Legal A := by legal) (hx : Legal x := by legal) :
    (∑ₑ i, Hom.single A i (x i)) = pi x := by
  ext j
  rw [eval_sum, eval_pi, sum_eq_single j, Hom.eval_single_self]
  intro i h
  rw [Hom.eval_single_of_ne (Ne.symm h)]

theorem sum_single_eval (x : (Πₕ i, A i).El s)
    (hA : Legal A := by legal) :
    (∑ₑ i, Hom.single A i (x.eval i)) = x := by
  rw [sum_single,pi_eta]

end Obj.El

end OAI.NumberTheory.RankCircuits.HX
