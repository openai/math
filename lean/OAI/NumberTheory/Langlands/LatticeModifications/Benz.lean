module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plotter
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar

/-! # Shift algebra -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

theorem Car.adjust_eq
    {N C : Ac.{0}} [Tensor N] {F : AF N C} {A : Active F}
    {G : Type} [AddCommGroup G] {R : Graded N G}
    {g} {X Y : N} (f : Car R A g X Y) {h} (e : g = h) :
    f.adjust h = f.regrade e := by
  classical
  exact dite_eq_left e

namespace PIT

open Supply
open scoped Ac

variable {I : Type} {M : Machine I} {H : Hedge M} {U : UFrame I}
  {x y z : Aglet I} {a b c : Grain M.N}

namespace Aglet

theorem grade_add (i) (h : Disjoint (x.w i) (y.w i)) :
    (x+y).grade i = x.grade i + y.grade i := deg_union h

theorem year_add (i) (h : Disjoint (x.w i) (y.w i)) :
    (x+y).year i = x.year i + y.year i := Tokens.width_union h

namespace Free

theorem symm (h : Free U x y) : Free U y x := h.mono fun _ p => p.symm
theorem zero (U : UFrame I) (x) : Free U 0 x := .of_forall fun _ => disjoint_bot_left
theorem add (h : Free U x z) (j : Free U y z) : Free U (x+y) z :=
  (h.and j).mono fun _ => Finset.disjoint_union_left.mpr
theorem left (h : Free U (x+y) z) : Free U x z :=
  h.mono fun _ q => (Finset.disjoint_union_left.mp q).1
theorem right (h : Free U (x+y) z) : Free U y z :=
  h.mono fun _ q => (Finset.disjoint_union_left.mp q).2

end Free
end Aglet

open Aglet

theorem plus_delta (a b : Grain M.N) (i : I)
    (h : Disjoint (a.ag.w i) (x.w i)) (j : Disjoint (b.ag.w i) (x.w i)) :
    b.ag.grade i - a.ag.grade i = (b.ag+x).grade i - (a.ag+x).grade i := by
  rw [grade_add _ h, grade_add _ j, add_sub_add_right_eq_sub]

theorem Shoot.plus_val (f : Shoot M a b) (i : I)
    (h : Disjoint (a.ag.w i) (x.w i)) (j : Disjoint (b.ag.w i) (x.w i)) :
    (f.plus x).val i = (f.val i).regrade (plus_delta a b i h j) :=
  Car.adjust_eq _ _

theorem sow_val (g : Coins M x.w) (i : I)
    (e : x.grade i = y.grade i - a.ag.grade i) :
    (sow g a y).val i = (seedCar M i (g i) (a.aux i)).regrade e :=
  Car.adjust_eq _ _

namespace Shoot

theorem Same.plus {f k : Shoot M a b} (s : f.Same U k) (x : Aglet I) :
    (f.plus x).Same U (k.plus x) :=
  s.mono fun _ p => congrArg (fun t => Car.adjust t _) p


theorem plus_seq (f : Shoot M a b) (g : Shoot M b c)
    (h : Free U a.ag x) (j : Free U b.ag x) (k : Free U c.ag x) :
    ((f.seq g).plus x).Same U ((f.plus x).seq (g.plus x)) := by
  filter_upwards [h,j,k] with i ha hb hc
  rw [plus_val _ _ ha hc]
  change ((f.val i).seq (g.val i)).regrade _ =
    ((f.plus x).val i).seq ((g.plus x).val i)
  unfold Ent.seq
  erw [plus_val f _ ha hb, plus_val g _ hb hc,
    Car.regrade_thenTo, Car.thenTo_regrade, Car.thenTo_change]
  rfl

theorem plus_sow (g : Coins M y.w) {b : Aglet I}
    (e : b = a.ag+y) (k : Free U a.ag y) (j : Free U b x) :
    ((sow g a b).plus x).Same U (sow g (a.plus x) (b+x)) := by
  subst b
  filter_upwards [k,j.left,j] with i ky u v
  have z : y.grade i = (a.ag+y).grade i - a.ag.grade i := by
    rw [grade_add _ ky, add_sub_cancel_left]
  have m := z.trans (plus_delta a ((a.ag+y).bed a.aux) i u v)
  erw [plus_val (sow g a (a.ag+y)) _ u v, sow_val g _ z, Car.regrade_regrade,
    sow_val g (a := a.plus x) (y := a.ag+y+x) _ m]
  rfl

end Shoot


theorem permits.plus {G : Guard M} {f : Shoot M a b} (p : permits U G f)
    (h : Free U a.ag x) (j : Free U b.ag x) :
    permits U G (f.plus x) := by
  filter_upwards [p,h,j] with i w u v
  rw [Shoot.plus_val f _ u v]
  exact Guard.accepts_regrade w _

theorem permitsSow.sow {G : Guard M} {g : Coins M x.w} (p : permitsSow U G g)
    {b : Aglet I} (e : b = a.ag+x) (k : Free U a.ag x) : permits U G (sow g a b) := by
  subst b
  filter_upwards [p,k] with i w d
  rw [sow_val g i (a := a) (y := a.ag+x) (by rw [grade_add _ d, add_sub_cancel_left])]
  exact Guard.accepts_regrade (w _) _

namespace Hedge

theorem Legal.plus {f : Shoot M a b} (p : H.Legal f)
    (h : Free H.st.U a.ag x) (j : Free H.st.U b.ag x) :
    H.Legal (f.plus x) :=
  ⟨by
    filter_upwards [p.width,h,j] with i w u v
    change (a.ag+x).year i ≤ (b.ag+x).year i
    rw [year_add _ u, year_add _ v]
    exact add_le_add_left w _,
   permits.plus (G := Guard.ofRegion H.region) p.supports h j,
   permits.plus p.accepts h j⟩

theorem Ready.add (h : H.Ready x) (j : H.Ready y) (d : Free H.st.U x y) :
    H.Ready (x+y) :=
  ⟨Usage.union h.usage j.usage, Approaches.union h.width j.width d⟩


theorem Grown.plus (v : H.Grown a) (h : H.Ready x) (d : Free H.st.U a.ag x) :
    H.Grown (a.plus x) :=
  let k := v.ready.add h d
  ⟨k.usage,k.width,v.bound⟩

end Hedge

theorem fields.permitsSow {r : Region M} {Y} {g : Coins M Y} (p : fields U r g) :
    permitsSow U (Guard.ofRegion r) g :=
  p.mono fun _ w E =>
    ((M.bench _).s.supports_passive _ (tRUnit E).inv).seq (w.wl E)

namespace Turnip
variable {T : Turnip M} {g : Coins M x.w}

theorem Nice.legal (n : T.Nice H x g) {b : Aglet I}
    (e : b = a.ag+x) (k : Free H.st.U a.ag x) : H.Legal (sow g a b) :=
  ⟨by
    subst b
    filter_upwards [n.width.le,k] with i h d
    rw [n.blank] at h
    change a.ag.year i ≤ (a.ag+x).year i
    rw [year_add _ d]
    exact le_add_of_nonneg_right h,
   n.supports.permitsSow.sow e k, n.permits.sow e k⟩

theorem Nice.sown (n : T.Nice H x g) {b : Aglet I}
    (e : b = a.ag+x) (k : Free H.st.U a.ag x) : T.Sown H (sow g a b) := by
  subst b; exact .intro a x g _ n k (.refl ..)


theorem Sown.same {f f' : Shoot M a b} (h : T.Sown H f)
    (e : f.Same H.st.U f') : T.Sown H f' := by
  cases h with
  | intro x g d n k s => exact .intro _ _ _ _ n k (e.symm.trans s)

theorem Sown.plus {f : Shoot M a b} (h : T.Sown H f)
    (j : Free H.st.U b.ag x) : T.Sown H (f.plus x) := by
  cases h with
  | intro y g d n k s =>
    change Free H.st.U (a.ag+y) x at j
    have e : (a.ag+y)+x = (a.plus x).ag + y := add_right_comm ..
    have q := n.sown (a := a.plus x) e (k.add j.right.symm)
    exact q.same ((s.plus x).trans (Shoot.plus_sow g rfl k j)).symm

theorem Sown.width {f : Shoot M a b} (h : T.Sown H f) : a.width = b.width := by
  cases h with
  | intro x _ _ n _ _ =>
    change a.width = a.width + x.width
    rw [n.blank, add_zero]

end Turnip
end PIT
end OAI.NumberTheory.Langlands.LatticeModifications
