module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Accord
public import OAI.NumberTheory.Langlands.FundamentalCurve.Polarity

/-!
# Polarized sheets and the odd line
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio

open CategoryTheory Sites Shape

variable {k : Type} [Field k] {D E : Display k}
variable {S T U : Type} {P : Sheet D S} {Q : Sheet D T} {R : Sheet D U}

abbrev flip (p : S × Poles) := (p.1,Poles.swap p.2)

/-- A framed double cover over a sheet, marked by its projection and
involution. -/
structure Tint (P : Sheet D S) where
  double : Sheet D (S × Poles)
  over {X Y} (f : X ⟶ Y) (x p) : (double.trans f x p).1 = P.trans f x p.1
  swap {X Y} (f : X ⟶ Y) (x p) : flip (double.trans f x p) = double.trans f x (flip p)

namespace Tint

variable (A : Tint P)

def fst : SheetMap A.double P where
  val _ _ := Prod.fst
  locally _ := .const _
  natural := A.over

def reverse : SheetMap A.double A.double where
  val _ _ := flip
  locally _ := .const _
  natural := A.swap

abbrev pull (f : DisplayMap E D) : Tint (P.pull f) where
  double := A.double.pull f
  over a := A.over (f.map a)
  swap a := A.swap (f.map a)

structure KnotOver (u : Knot P Q) (A : Tint P) (B : Tint Q)
    extends Knot A.double B.double where
  over (X x p) : (val X x p).1 = u.val X x p.1
  swap (X x p) : flip (val X x p) = val X x (flip p)
variable {A} {B : Tint Q} {u : Knot P Q}

namespace KnotOver
variable (g : KnotOver u A B)
abbrev trans {C : Tint R} {v : Knot Q R} (h : KnotOver v B C) :
    KnotOver (u.trans v) A C where
  toKnot := g.toKnot.trans h.toKnot
  over _ _ _ := (h.over ..).trans (congrArg _ (g.over ..))
  swap _ _ _ := (h.swap ..).trans (congrArg _ (g.swap ..))

abbrev symm : KnotOver u.symm B A where
  toKnot := g.toKnot.symm
  over X x p := (u.bij X x).1 (by rw [← g.over]; simp)
  swap X x p := (g.bij X x).1 (by rw [← g.swap]; simp)

abbrev pull (f : DisplayMap E D) :
    KnotOver (u.view f.view) (A.pull f) (B.pull f) where
  toKnot := g.toKnot.view f.view
  over X := g.over (f.obj X)
  swap X := g.swap (f.obj X)

end KnotOver
theorem change (A : Tint P) (u : Knot P Q) :
    ∃ B : Tint Q, Nonempty (KnotOver u A B) := by
  let e X x := (Equiv.ofBijective _ (u.bij X x)).prodCongr (Equiv.refl Poles)
  have le X : IsLocallyConstant (e X) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    refine ((u.locally X).eventually_eq x).mono fun y h => ?_
    simp only [e,h]
  let q {X Y} (f : X ⟶ Y) x : Shuffle (T × Poles) :=
    .ofPerm (((e Y (locMap f x)).symm.trans (A.double.trans f x).toPerm).trans (e X x))
  have l {X Y} (f : X ⟶ Y) : IsLocallyConstant (q f) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [(le X).eventually_eq x,
      ((le Y).comp_continuous (locMap f).continuous).eventually_eq x,
      (locallyDiscrete (A.double.trans f).continuous).eventually_eq x] with y h m b
    dsimp at m
    simp only [q,h,m,b]
  let q' : Sheet D (T × Poles) := {
    trans f := ⟨_,(l f).continuous⟩
    trans_id _ _ := Shuffle.ext (by simp [q])
    trans_comp _ _ _ := Shuffle.ext (by simp [q]) }
  let t : Knot A.double q' := {
    val X x := e X x
    locally X := (le X).comp (fun f => ⇑f)
    natural _ _ _ := by simp [q',q]
    bij X x := (e X x).bijective }
  exact ⟨{
    double := q'
    over f x p := by
      obtain ⟨p,rfl⟩ := (t.bij _ (locMap f x)).2 p
      rw [← t.natural]
      change u.val _ _ (A.double.trans f x p).1 = _
      rw [A.over,u.natural]; rfl
    swap f x p := by
      obtain ⟨p,rfl⟩ := (t.bij _ (locMap f x)).2 p
      change _ = q'.trans _ _ (t.val _ _ (flip p))
      rw [← t.natural,← t.natural,← A.swap]
      rfl
  },⟨⟨t,fun _ _ _ => rfl,fun _ _ _ => rfl⟩⟩⟩
def sign (v : S × Poles → T × Poles) (s : S) := Polar.unit (v (s,Poles.pos)).2

theorem odd {w : T × Poles → U × Poles} (h : ∀ p, flip (w p) = w (flip p)) (t p) :
    (w (t,p)).2.val = p.val * (w (t,Poles.pos)).2.val :=
  (Poles.odd (fun p => (w (t,p)).2.val)).mp
    (fun p => congrArg (fun q => q.2.val) (h (t,p)).symm) p

theorem multiply (v : S × Poles → T × Poles) {w : T × Poles → U × Poles}
    (h : ∀ p, flip (w p) = w (flip p)) (s) :
    sign (w ∘ v) s = sign w (v (s,Poles.pos)).1 * sign v s := by
  ext ⟨⟩ ⟨⟩
  rw [Units.val_mul, Matrix.mul_apply, Fintype.sum_unique,mul_comm]
  exact odd h _ _

def line (A : Tint P) : SheetBundle P Unit where
  mat f := ⟨fun x => sign (A.double.trans f x),
    ((locallyDiscrete (A.double.trans f).continuous).comp
      (fun p => sign p)).continuous⟩
  mat_id _ _ _ := by ext ⟨⟩ ⟨⟩; simp [sign,Polar.unit,Poles.pos]
  mat_comp f g x s := by
    have h := multiply (A.double.trans g (locMap f x)) (A.swap f x) s
    rw [A.over] at h
    simp only [ContinuousMap.coe_mk,A.double.trans_comp]
    exact h
theorem KnotOver.line (g : KnotOver u A B) : Aligned u A.line B.line :=
  Alike.of_gauge {
    val X := ⟨_,((g.locally X).comp sign).continuous⟩
    natural {X Y} f x s := by
      have a := multiply (A.double.trans f x) (g.swap X x) s
      have b := multiply (g.val Y (locMap f x)) (B.swap f x) s
      rw [A.over] at a
      rw [g.over] at b
      exact a.symm.trans ((congrArg (sign · s) (funext <| g.natural f x)).trans b)
  }

end Tint
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio
