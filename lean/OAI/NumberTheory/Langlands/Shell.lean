module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormShift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.TwistSlope
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HN
public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.State

/-!
# HN prefixes of forms, with framed representatives
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

open ArithmeticIntersections Arith Walk

variable {R : Arith} {X Y Z : R.G}

abbrev Shell (X : R.G) := Arith.Frame X

@[instance_reducible] def wrap (A : R.Bundle) : Shell A.gen := ⟨_,A.iso,A.isBundle⟩

def mount (L : Form X) : Shell X := wrap L.rep

instance _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Frame.instBundle (A : Frame X) :
    IsBundle A.obj := A.isBundle

namespace Shell
variable (A : Shell X) (B : Shell Y) (C : Shell Z)

def form : Form X := A.bundle.form

def map (f : Mor A.obj B.obj) : Mor X Y := A.bundle.map B.bundle f

theorem mount_form (L : Form X) : (mount L).form = L := L.form_rep

theorem integral (f : Mor X Y) :
    A.form.Integral B.form f ↔ ∃ g, A.map B g = f := by
  exact Bundle.integral_form ..

theorem ext {f g} (h : A.map B f = A.map B g) : f = g :=
  Bundle.map_injective _ _ h

theorem map_seq (f : Mor A.obj B.obj) (g : Mor B.obj C.obj) :
    A.map C (f ≫ₐ g) = A.map B f ≫ₐ B.map C g :=
  A.bundle.map_seq B.bundle C.bundle f g

theorem map_aid : A.map A (aid _) = aid _ := Bundle.map_aid _

def fiber (u : Sb A.obj) : Sb X := A.bundle.fiber u

@[instance_reducible] def tensor : Shell (X ⊗ₒ Y) := wrap (A.bundle.tensor B.bundle)

@[instance_reducible] def move (e : IsoA X Y) : Shell Y := wrap (A.bundle.reframe e)

theorem form_tensor : (A.tensor B).form = A.form.tensor B.form :=
  (Bundle.tensor_form ..).symm

theorem form_move (e : IsoA X Y) : (A.move e).form = A.form.reframe e :=
  (A.bundle.reframe_form e).symm

theorem map_tensor {W : R.G} (D : Shell W) (f : Mor A.obj C.obj) (g : Mor B.obj D.obj) :
    (A.tensor B).map (C.tensor D) (f ⊗ₐ g) = A.map C f ⊗ₐ B.map D g :=
  A.bundle.map_tensor B.bundle C.bundle D.bundle ..

theorem map_move_left (e : IsoA X Z) (f : Mor A.obj B.obj) :
    (A.move e).map B f = e.inv ≫ₐ A.map B f :=
  A.bundle.map_reframe_left B.bundle e f

theorem map_move_right (e : IsoA Y Z) (f : Mor A.obj B.obj) :
    A.map (B.move e) f = A.map B f ≫ₐ e.hom :=
  A.bundle.map_reframe_right B.bundle e f

theorem fiber_push (f : Mor A.obj B.obj) (x) :
    B.fiber (f.push x) = (A.map B f).push (A.fiber x) :=
  A.bundle.fiber_push B.bundle ..

theorem mono_iff (f) : (A.map B f).Monic ↔ f.Monic :=
  A.bundle.monic_map_iff B.bundle f

theorem le {C : Shell X} : A.form ≤ C.form ↔ ∃ g, A.map C g = aid X :=
  (Form.le_iff ..).trans (integral ..)

theorem inj (f : Mor A.obj B.obj) : A.form.Integral B.form (A.map B f) :=
  (integral ..).mpr ⟨_,rfl⟩

variable (v : R.Place)

@[instance_reducible] def line (d : ℝ) : Shell (tUnit R.G) := wrap (v.lineBundle d)

theorem form_line (d) : (line v d).form = v.path d := Form.form_rep _

@[instance_reducible] def twist (d : ℝ) : Shell X :=
  ((line v d).tensor A).move (tLUnit X)

theorem form_twist (d) : (A.twist v d).form = A.form.shift v d := by
  rw [twist,form_move,form_tensor,form_line]
  rfl

theorem map_twist (d) (f : Mor A.obj B.obj) :
    (A.twist v d).map (B.twist v d) (aid (v.line d) ⊗ₐ f) = A.map B f := by
  unfold twist
  rw [map_move_left,map_move_right,map_tensor]
  erw [map_aid (line v d),
    tLUnit_nat,IsoA.inv_hom_seq]

end Shell

variable (v : R.Place)

/-- Price d for a gate between two forms at the reference place.
Equivalent to a twist budget. -/
def Toll (L : Form X) (M : Form Y) (f : Mor X Y) (d : ℝ) :=
  L.Integral (M.shift v d) f

variable {v} {L : Form X} {M : Form Y} {N : Form Z} {f : Mor X Y} {g : Mor Y Z}
    {a b d : ℝ}

theorem pay_le {L' : Form X} {M' : Form Y} (h : L.Integral M f)
    (l : L' ≤ L) (r : M ≤ M') : L'.Integral M' f := by
  simpa using (((Form.le_iff ..).mp l).seq h).seq ((Form.le_iff ..).mp r)

namespace Toll

theorem zero : Toll v L M f 0 ↔ L.Integral M f := by rw [Toll,Form.shift_zero]

theorem aid_iff {M : Form X} : Toll v L M (aid X) d ↔ L ≤ M.shift v d :=
  (Form.le_iff ..).symm

theorem shift (h : Toll v L M f d) (k : a+d ≤ b) :
    (L.shift v a).Integral (M.shift v b) f := by
  have e := Form.Integral.shift v h (show a ≤ b-d by exact le_sub_iff_add_le.mpr k)
  rwa [Form.shift_shift,add_sub_cancel] at e

theorem mono (h : Toll v L M f a) (k : a ≤ b) : Toll v L M f b :=
  pay_le h le_rfl (Form.shift_mono v le_rfl k)

theorem free (h : L.Integral M f) (k : 0 ≤ d) : Toll v L M f d :=
  (zero.mpr h).mono k

theorem id (k : 0 ≤ d) : Toll v L L (aid X) d :=
  free ((Form.le_iff ..).mp le_rfl) k

theorem seq (h : Toll v L M f a) (k : Toll v M N g b) : Toll v L N (f ≫ₐ g) (a+b) :=
  Form.Integral.seq h (k.shift le_rfl)

theorem trans {M N : Form X} (h : Toll v L M (aid X) a) (k : Toll v M N (aid X) b) :
    Toll v L N (aid X) (a+b) := by simpa using h.seq k

end Toll

/-- Commensurable at finite reference pole. -/
def Kin (v : R.Place) (L M : Form X) : Prop :=
  (∃ a, Toll v L M (aid X) a) ∧ (∃ b, Toll v M L (aid X) b)

namespace Kin

variable {M N : Form X}

theorem refl : Kin v L L :=
  ⟨⟨0, Toll.id le_rfl⟩,⟨0, Toll.id le_rfl⟩⟩

theorem symm (h : Kin v L M) : Kin v M L := ⟨h.2,h.1⟩

theorem trans (h : Kin v L M) (k : Kin v M N) : Kin v L N := by
  obtain ⟨⟨a,u⟩,⟨b,u'⟩⟩ := h
  obtain ⟨⟨c,w⟩,⟨d,w'⟩⟩ := k
  exact ⟨⟨_, u.trans w⟩,⟨_, w'.trans u'⟩⟩

theorem from_shift (v : R.Place) (L : Form X) (d) : Kin v L (L.shift v d) :=
  ⟨⟨-d,Toll.aid_iff.mpr (by simp)⟩,⟨d,Toll.aid_iff.mpr le_rfl⟩⟩

theorem shift (h : Kin v L M) (d) : Kin v L (M.shift v d) :=
  h.trans (from_shift ..)

theorem upper (h : Kin v L M) : ∃ d ≥ 0, L ≤ M.shift v d :=
  let ⟨d,g⟩ := h.1
  ⟨_,le_max_left 0 d, Toll.aid_iff.mp (g.mono (le_max_right _ _))⟩

theorem lower (h : Kin v L M) : ∃ d ≥ 0, M.shift v (-d) ≤ L := by
  obtain ⟨d,k,g⟩ := h.symm.upper
  exact ⟨d,k,by simpa using Form.shift_mono v g (le_refl (-d))⟩

end Kin

variable [Compatible R]

/-- Generic HN cut of a form (inclusive convention). -/
def dawn (L : Form X) (a : ℝ) : Sb X := L.rep.hn.ge a

theorem dawn_sends (h : L.Integral M f) (a) : f.Sends (dawn L a) (dawn M a) :=
  Mor.sends_iff_push.mpr (Bundle.Integral.hn h a)

theorem dawn_le {M : Form X} (h : L ≤ M) (a) : dawn L a ≤ dawn M a := by
  simpa using Mor.sends_iff_push.mp (dawn_sends ((Form.le_iff ..).mp h) a)

theorem dawn_form (A : R.Bundle) (a) : dawn A.form a = A.hn.ge a := by
  let B := A.form.rep
  have g := A.form.form_rep
  have h : A.Integral B (aid _) :=
    (Bundle.integral_form A B _).mp ((Form.le_iff ..).mp g.ge)
  have k : B.Integral A (aid _) :=
    (Bundle.integral_form B A _).mp ((Form.le_iff ..).mp g.le)
  have i := h.hn a
  have j := k.hn a
  rw [Mor.aid_push] at i j
  exact le_antisymm j i

theorem Shell.fiber_trunc (A : Shell X) (a) :
    A.fiber (R.trunc a A.obj) = dawn A.form a :=
  (A.bundle.fiber_trunc a).trans (dawn_form ..).symm

theorem dawn_anti (L : Form X) : Antitone (dawn L) := by
  intro i j h
  have l := L.rep.monotone_fiber (R.trunc_antitone _ h)
  rw [Bundle.fiber_trunc,Bundle.fiber_trunc] at l
  exact l

theorem dawn_shift (hv : v.weight = 1) (L : Form X) (d a) :
    dawn (L.shift v d) a = dawn L (a-d) := by
  induction L using Form.induction with
  | _ A =>
    have e : A.form.shift v d = (A.twist (v.twist d)).form :=
      (A.form_twist (v.twist d)).symm
    rw [e,dawn_form,dawn_form,Bundle.hn_twist,Score.ge_addConst,v.deg_twist,hv,one_mul]

theorem Toll.dawn_sends (h : Toll v L M f d) (hv : v.weight = 1) (a) :
    f.Sends (dawn L a) (dawn M (a-d)) := by
  rw [← dawn_shift hv]
  exact Lifting.dawn_sends h a

theorem Shell.dawn_top (A : Shell X) (a) :
    dawn A.form a = ⊤ ↔ SlopeGE a A.obj := by
  rw [Shell.form,dawn_form]
  exact (A.bundle.slopeGE_iff _).symm

theorem Shell.dawn_bot (A : Shell X) (a) :
    dawn A.form a = ⊥ ↔ SlopeLT a A.obj := by
  rw [Shell.form,dawn_form]
  exact (A.bundle.slopeLT_iff _).symm

/-- Bounded HN range. -/
def Caged (L : Form X) : Prop :=
  (∃ a, dawn L a = ⊤) ∧ (∃ a, dawn L a = ⊥)

namespace Caged

theorem neutral (A : R.Bundle) (h : A.Neutral) : Caged A.form :=
  ⟨⟨0,(dawn_form ..).trans ((A.slopeGE_iff _).mp (A.slopeGE_of_neutral h))⟩,
    ⟨1,(dawn_form ..).trans ((A.slopeLT_iff _).mp ((A.slopeLE_of_neutral h).lt zero_lt_one))⟩⟩

theorem kin (h : Caged L) (hv : v.weight = 1) {M : Form X} (k : Kin v L M) :
    Caged M := by
  obtain ⟨⟨a,x⟩,⟨b,y⟩⟩ := h
  obtain ⟨c,_,l⟩ := k.upper
  obtain ⟨d,_,u⟩ := k.symm.upper
  have low := dawn_le l a
  have high := dawn_le u (b+d)
  rw [x,dawn_shift hv] at low
  rw [dawn_shift hv, add_sub_cancel_right, y] at high
  exact ⟨⟨_,top_unique low⟩,⟨_,bot_unique high⟩⟩

open Filter

/-- Integral-index flag reads high through slope -i. -/
def flag (h : Caged L) : State (Sb X) where
  toFun i := dawn L (-i)
  mono' _ _ e := dawn_anti _ (neg_le_neg (Int.cast_le.mpr e))
  eventually_top' := by
    obtain ⟨a,x⟩ := h.1
    filter_upwards [tendsto_intCast_atTop_atTop.eventually (eventually_ge_atTop (-a))]
      with i e
    exact top_unique (x.ge.trans (dawn_anti _ (neg_le.mpr e)))
  eventually_bot' := by
    obtain ⟨a,x⟩ := h.2
    obtain ⟨n,en⟩ := exists_int_lt (-a)
    filter_upwards [eventually_le_atBot n] with i l
    have e := (Int.cast_le.mpr l).trans en.le
    exact bot_unique ((dawn_anti _ (le_neg.mpr e)).trans_eq x)

theorem flag_apply (h : Caged L) (i) : h.flag i = dawn L (-i) := rfl

end Caged

theorem Toll.sends (hv : v.weight = 1) {a : ℤ} (h : Toll v L M f a)
    (l : Caged L) (m : Caged M) (i) :
    f.Sends (l.flag i) (m.flag (i+a)) := by
  rw [l.flag_apply,m.flag_apply, Int.cast_add, neg_add, ← sub_eq_add_neg]
  exact h.dawn_sends hv _

namespace Shell
variable {A : Shell X} {B : Shell Y} {C : Shell X}
    {x : Sb A.obj} {y : Sb B.obj} {p : Sb X} {s : Sb Y}

section
omit [Compatible R]

def Saturates (A : Shell X) (p : Sb X) (x : Sb A.obj) :=
  A.bundle.IsSat p x

def sat (A : Shell X) (p : Sb X) := A.bundle.sat p

namespace Saturates
variable (h : A.Saturates p x)
include h

theorem unique {z} (k : A.Saturates p z) : x = z := Bundle.IsSat.unique h k

theorem fiber : A.fiber x = p := h.1

theorem le {z} : z ≤ x ↔ A.fiber z ≤ p := Bundle.IsSat.le_iff h

theorem sends (k : B.Saturates s y) (f : Mor A.obj B.obj) :
    f.Sends x y ↔ (A.map B f).Sends p s := by
  rw [Mor.sends_iff_push, k.le, fiber_push, h.fiber, ← Mor.sends_iff_push]

theorem twist (v : R.Place) (d : ℝ) :
    (A.twist v d).Saturates p ((tLeft (v.line d)).sub x) := by
  have := h.2
  let B := wrap (Bundle.of x.quot)
  let f := x.proj
  have e : (A.map B f).ker = p :=
    (A.bundle.fiber_ker B.bundle f).symm.trans
      ((congrArg _ x.ker_proj).trans h.fiber)
  let A' := A.twist v d
  let B' := B.twist v d
  let g : Mor A'.obj B'.obj := aid (v.line d) ⊗ₐ f
  have a := (R.exact_left (v.line d)).leftExact.sub_ker x.proj
  rw [x.ker_proj] at a
  have i : (A'.map B' g).ker = p :=
    (congrArg Mor.ker (A.map_twist B v d f)).trans e
  rw [a, ← i]
  exact A'.bundle.isSat_ker B'.bundle g

theorem base : x = A.sat p := (Bundle.IsSat.sat_eq h).symm

theorem rk : R.rk x.obj = R.rank p.obj :=
  (A.bundle.rank_fiber x).symm.trans
    (congrArg (fun u : Sb X => R.rank u.obj) h.fiber)

end Saturates

end

theorem trunc (A : Shell X) (a) :
    A.Saturates (dawn A.form a) (R.trunc a A.obj) :=
  ⟨A.fiber_trunc a,(R.trunc_lt ..).isBundle⟩

theorem profile (A : Shell X) {L : Form X} (h : L ≤ A.form) (a) :
    A.Saturates (dawn L a) (A.sat (dawn L a)) ∧
    SlopeGE a (A.sat (dawn L a)).obj := by
  let C := mount L
  have e : C.form = L := mount_form L
  obtain ⟨f,j⟩ := (C.le).mp (e.le.trans h)
  let x := R.trunc a C.obj
  have i : C.Saturates (dawn L a) x :=
    (congrArg (fun Z : Form X => dawn Z a) e) ▸ C.trunc a
  have b : A.bundle.Rational (dawn L a) :=
    ⟨_, show A.fiber (f.push x) = _ by rw [C.fiber_push,j,Mor.aid_push,i.fiber]⟩
  let y := A.sat (dawn L a)
  have k : A.Saturates _ y := b.isSat
  have s := (i.sends k f).mpr (by rw [j,Mor.sends_iff_push,Mor.aid_push])
  have seq : ShortExactA s.restrict s.restrict.range.proj := by
    refine ⟨.of_seq (g := y.incl) ?_, s.restrict.exact_range,
      s.restrict.range.proj_epic⟩
    rw [s.restrict_incl]
    exact x.incl_monic.seq ((C.mono_iff A _).mp (by rw [j]; exact (IsoA.refl _).hom_monic))
  have t := R.rk_exact seq
  rw [k.rk, i.rk] at t
  have := R.rk_eq_zero.mp (left_eq_add.mp t)
  exact ⟨k, SlopeGE.extension seq (R.trunc_ge ..) (slopeGE_torsion ..)⟩

theorem trunc_twist (A : Shell X) (hv : v.weight = 1) {a b d} (e : b-d = a) :
    R.trunc b (A.twist v d).obj = (tLeft (v.line d)).sub (R.trunc a A.obj) := by
  have h := (A.twist v d).trunc b
  rw [form_twist,dawn_shift hv,e] at h
  exact h.unique ((A.trunc a).twist _ _)

section
omit [Compatible R]

theorem rk_line (v : R.Place) (d) : R.rk (v.line d) = 1 :=
  (v.lineBundle d).rank_eq_rk.symm.trans R.rank_unit

theorem deg_line (hv : v.weight = 1) (d) : R.deg (v.line d) = d :=
  (v.path_deg d).trans (by rw [hv,one_mul])

theorem net_twist (U : R.C) (hv : v.weight = 1) (d r) :
    R.net r (v.line d ⊗ₒ U) = R.net (r-d) U := by
  rw [net,net,R.deg_tensor,R.rk_tensor,rk_line,deg_line hv]
  ring

end

theorem net_twist_trunc (A : Shell X) (hv : v.weight = 1) {a b d} (e : b-d = a) (r) :
    R.net r (R.trunc b (A.twist v d).obj).obj =
      R.net (r-d) (R.trunc a A.obj).obj := by
  rw [A.trunc_twist hv e,
    ← R.net_iso _ ((R.exact_left _).leftExact.objComp_isIso _).iso]
  exact net_twist _ hv ..

theorem call_twist (A : Shell X) (hv : v.weight = 1) (d r) :
    R.call r (A.twist v d).obj = R.call (r-d) A.obj :=
  A.net_twist_trunc hv rfl r

end Shell
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
