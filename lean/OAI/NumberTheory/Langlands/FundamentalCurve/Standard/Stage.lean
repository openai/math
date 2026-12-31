module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Middle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Suitability

/-!
# The standard stage

Paper 2, fc:standard:stage (`StageData.stage`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Shadow TimeGroup

variable {G : Ground} {A : Arena G} {k W : Type} [Field k] {P : Pool W}
  {d : Model k P}
  {E : Nat.Primes → Type}

/-- Central time injection. -/
def time (G : Ground) (t : ℝ) : G.Z := (Multiplicative.ofAdd t,1)

theorem time_add (G : Ground) (t u) : time G (t+u) = time G t * time G u :=
  Prod.ext rfl (mul_one _).symm

theorem time_zero (G : Ground) : time G 0 = 1 := rfl

/-- Inputs to the standard stages. In the application, the score
is for scalar horizontal wires; `E` indexes evaluations. -/
structure StageData (E : Nat.Primes → Type) (A : Arena G) (d : Model k P) where
  sc : Scores A d.R
  [play : sc.Play d]
  circles : Circles A
  scope : Scope E d
  palette : Palette scope.model
  center : {p : Nat.Primes} → E p → A.Pt

attribute [instance] StageData.play

namespace StageData

variable (D : StageData E A d) (S : Retained)

/-- The standard-stage background depth condition. -/
abbrev OK := Allowed D.sc D.circles S True

def profile (x) (t) := D.sc.tr (time G t) x

theorem profile_zero {x} (h : D.sc.rat x) : D.profile x 0 = x := D.sc.tr_one h

theorem profile_add {x} (h : D.sc.rat x) (t u) :
    D.profile x (t+u) = D.profile (D.profile x u) t := by
  unfold profile
  rw [add_comm,time_add,D.sc.tr_mul _ _ h]

structure Tracks (w : Finset P.I) (x : d.R) (f : Families (D.scope.models S)) : Prop where
  ok : D.OK S x
  mem : x ∈ d.onWord w
  reads (a r) : D.scope.Reads (D.profile x) a.val r (f a)

def background : Background (D.scope.models S) where
  bg w := {
    carrier := {f | ∃ x, D.Tracks S w x f}
    add_mem' := by
      rintro f g ⟨x,h⟩ ⟨y,j⟩
      refine ⟨x+y,h.ok.add j.ok,(d.onWord w).add_mem h.mem j.mem,fun a r => ?_⟩
      have e : D.profile (x+y) = _ := funext fun _ => D.sc.tr_add _ h.ok.rat j.ok.rat
      rw [e]; exact (h.reads a r).add (j.reads a r)
    mul_mem' := by
      rintro f g ⟨x,h⟩ ⟨y,j⟩
      refine ⟨x*y,Allowed.combo D.sc.mul h.ok j.ok,(d.onWord w).mul_mem h.mem j.mem,fun a r => ?_⟩
      have e : D.profile (x*y) = _ := funext fun _ => D.sc.mul.tr _ h.ok.rat j.ok.rat
      rw [e]; exact (h.reads a r).mul (j.reads a r)
    algebraMap_mem' := by
      intro x
      have h := D.sc.clear_algebraMap x
      refine ⟨_,Allowed.of_clear h,(d.onWord w).algebraMap_mem x,fun a r => ?_⟩
      have e : D.profile (algebraMap k _ x) = _ := funext fun _ => D.sc.tr_clear _ h
      rw [e]; exact Scope.Reads.scalar _
  }
  mono := by
    rintro _ _ i _ ⟨x,h⟩
    exact ⟨x,h.ok,d.mono i h.mem,h.reads⟩
  valid := by
    rintro w f ⟨x,h⟩ a
    exact (h.reads a (Classical.ofNonempty)).supp (fun _ => D.sc.tr_word _ h.ok.rat h.mem)
  move := by
    rintro w f p ⟨x,h⟩
    refine ⟨_, (Allowed.pres (D.sc.pres_move p)).mpr h.ok,d.move_mem p h.mem,fun a r => ?_⟩
    have e : D.profile (d.move p x) = _ := funext fun _ => (D.sc.pres_move p).tr _ h.ok.rat
    rw [e]; exact (h.reads a r).move p

/-- Standard stage, defining the shadow algebra stack. We encode
the dual orientation by primal opposite arrows (product reversal
does not change commutation tests). -/
def stage : Stage (D.scope.models S) where
  toBackground := D.background S
  toPalette := restrictPalette _ D.palette

def origin (f : Families (D.scope.models S)) : d.R := f (.gen 0)

variable {D S}

namespace Tracks
variable {w : Finset P.I} {x : d.R} {f : Families (D.scope.models S)}
    (h : D.Tracks S w x f)
include h

theorem origin : D.origin S f = x :=
  Eq.trans (h.reads (.gen 0) ()) (D.profile_zero h.ok.rat)

theorem ext {v g} (j : D.Tracks S v x g) : f = g :=
  funext fun a => (h.reads a Classical.ofNonempty).unique (j.reads a Classical.ofNonempty)

theorem bg : f ∈ (D.stage S).bg w := ⟨x,h⟩
end Tracks

variable (D S)

theorem bg (w f) : f ∈ (D.stage S).bg w ↔ D.Tracks S w (D.origin S f) f := by
  refine ⟨?_,Tracks.bg⟩
  rintro ⟨x,h⟩
  exact h.origin.symm ▸ h

abbrev read : (D.stage S).Chart →ₐ[k] d.R := (D.stage S).read (.gen 0)

theorem tracks {x w} (h : x ∈ (D.stage S).word w) :
    D.Tracks S w (D.read S x) ((D.stage S).values x) :=
  (D.bg ..).mp (Stage.Obs.bg h)

theorem ok (x) : D.OK S (D.read S x) :=
  (D.tracks S x.cover.choose_spec).ok

theorem read_at (x a r) :
    D.scope.Reads (D.profile (D.read S x)) a.val r ((D.stage S).read a x) :=
  (D.tracks S x.cover.choose_spec).reads a r

theorem read_gen (x t) :
    (D.stage S).read (.gen t) x = D.profile (D.read S x) t :=
  D.read_at S x (.gen t) ()

theorem injective : Function.Injective (D.read S) := by
  intro x y h
  refine Stage.Chart.ext fun a => (D.read_at S x a Classical.ofNonempty).unique ?_
  rw [h]; exact D.read_at ..

variable {S} {T U : Retained}

/-- Deletion. -/
def delete (h : S ⊆ T) : (D.stage S).Subst (D.stage T) where
  index := Kept.incl h
  ident _ := .refl _
  bg := by
    rintro w f ⟨x,g⟩
    exact ⟨x,g.ok.mono h,g.mem,fun a => g.reads (Kept.incl h a)⟩

theorem delete_refl : D.delete (S := S) (by rfl) = Stage.Subst.refl _ := rfl

theorem delete_trans (h : S ⊆ T) (i : T ⊆ U) :
    (D.delete h).trans (D.delete i) = D.delete (h.trans i) := rfl

/-- Our palette choice identifies rows for deletion. -/
def canonical (h : S ⊆ T) : (D.delete h).Record :=
  (1 : (D.stage S).Rows)

theorem delete_read (h : S ⊆ T) (x) :
    D.read S ((D.delete h).map (D.canonical h) x) = D.read T x :=
  d.move_one _

variable (S)

/-- Time action. -/
def turn (u : ℝ) : (D.stage S).Subst (D.stage S) where
  index := Kept.shift u
  ident _ := .refl _
  bg := by
    rintro w f ⟨x,g⟩
    refine ⟨D.profile x u, g.ok.tr _, D.sc.tr_word _ g.ok.rat g.mem, fun a r => ?_⟩
    rw [← funext (fun t => D.profile_add g.ok.rat t u)]
    exact (g.reads (Kept.shift u a) (r.shift u)).shift

private def atSetting (a : Kept E S) (x : a.val.axis.Setting) :
    Σ b, (D.scope.models S b).Identification (D.scope.models S a) :=
  ⟨⟨⟨_,x⟩,a.property⟩,.refl _⟩

theorem turn_zero : D.turn S 0 = Stage.Subst.refl _ :=
  subst_ext fun a => congrArg (D.atSetting S a) (Axis.shift_zero _ a.val.setting)

theorem turn_add (t u) : D.turn S (t+u) = (D.turn S t).trans (D.turn S u) :=
  subst_ext fun a => congrArg (D.atSetting S a) (Axis.shift_add t u _ a.val.setting)

theorem turn_read (u p x) : D.read S ((D.turn S u).map p x) =
    d.move ((D.turn S u).wireMove p) (D.profile (D.read S x) u) :=
  congrArg _ ((D.read_gen S x (0+u)).trans (by rw [zero_add]))

variable {S}

theorem delete_turn (h : S ⊆ T) (u) :
    (D.delete h).trans (D.turn T u) = (D.turn S u).trans (D.delete h) := rfl

/-- Compatibility with the score calculations, including the
pitch estimate at a retained prime on a scalar-family profile.
Finite evaluation values used only at strict maps. -/
structure Good : Prop where
  rank (x) : D.scope.rank x = D.sc.rank x
  over {p} (e : E p) : D.circles.over p (D.center e)
  pole {p} (e : E p) {x} {a : ℝ} : D.sc.rat x → 0 ≤ a → -↑a ≤ D.sc.depth (D.center e) x →
    (D.scope.window e).pole a x
  q {p} (e : E p) {x t} : D.sc.StrictAt (D.center e) x → 0 ≤ t →
    (D.scope.window e).q 0 t x = D.sc.q (D.center e) t x
  pitched {S x p} : D.OK S x → p ∈ S → D.scope.Pitched (D.profile x) p

namespace Good

variable {D} (h : D.Good)
include h

theorem bounded {x} (g : D.OK S x) (p) : D.scope.Bounded (D.profile x) p := by
  obtain ⟨c,b⟩ := g.bounded trivial p
  refine ⟨|c|,abs_nonneg _,fun t e => h.pole e (D.sc.rat_tr _ g.rat) (by positivity) ?_⟩
  unfold profile
  rw [D.sc.depth_tr _ _ g.rat, mul_comm |c|, ← EReal.coe_neg, ← mul_neg,EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left
    ((EReal.coe_le_coe (neg_abs_le _)).trans (b _ (D.circles.action (h.over e) (time _ t))))
    (by exact_mod_cast (Real.exp_pos t).le)

theorem tracks {w x} (g : D.OK S x) (m : x ∈ d.onWord w) : ∃ f, D.Tracks S w x f := by
  have t (u) : D.profile x u ∈ d.onWord w := D.sc.tr_word _ g.rat m
  choose f hf using Scope.admission t (h.bounded g) (fun _ => h.pitched g)
  exact ⟨f,g,m,hf⟩

theorem closed : D.scope.Closed := by
  intro x y approx
  apply sub_eq_zero.mp
  apply D.sc.rank_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (D.sc.rank_nonneg _)
  obtain ⟨z,c,r⟩ := approx _ (half_pos hε)
  rw [h.rank] at r
  have e : x*y-y*x = (x-z)*y - y*(x-z) := by rw [sub_mul,mul_sub,c.eq]; abel
  rw [e, sub_eq_add_neg ((x-z)*y),zero_add]
  apply (D.sc.rank_add ..).trans
  rw [D.sc.rank_neg]
  exact (add_le_add ((D.sc.mul.rank_left ..).trans r)
    ((D.sc.mul.rank_right ..).trans r)).trans_eq (add_halves ε)

end Good
end StageData
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
