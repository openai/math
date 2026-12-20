/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Reads

/-!
# Leakage on views

Normalized in the larger unit.
-/

public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth HX
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}

open HX.Obj
variable {V W U : (C.views g).Obj} {X X' : V.carrier.Flag} {Y Y' : W.carrier.Flag}

namespace Obj

/-- V's carrier, larger unit. -/
abbrev jointUnit (V W : (C.views g).Obj) : C.View g :=
  ⟨V.carrier,max V.unit W.unit,lt_of_lt_of_le V.pos (le_max_left ..), by
    rtrop [V.small_dim],V.le⟩

@[legal] theorem legal_jointUnit : Legal (@jointUnit G g κ C) := by unfold jointUnit; legal

theorem _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Flag.leak_const
    {A B : C.Obj} (f : A ⟶ₕ B) (a ma) :
    (A.const a ma).leak f (B.const a ma) = 0 := by
  apply Flag.leak_eq_zero
  intro t; simp; split <;> simp

variable (f : V.carrier ⟶ₕ W.carrier)

theorem small_leak (hx : X.Fits g) (hy : Y.Fits g) :
    (V.jointUnit W).Small (X.leak f Y) := by
  rw [Flag.leak_d₁]
  let T := W.jointUnit V
  have r := T.small_d₁ hy (hx.feed hy f)
  rwa [Chart.Small,Chart.rel,show (V.jointUnit W).unit = T.unit from max_comm ..]

variable {p p' : V.Pt} {q q' : W.Pt}

private theorem leak_triangle' (x : V.Projects X p) (y : W.Projects Y q)
    (x' : V.Projects X' p') (y' : W.Projects Y' q') :
    (V.jointUnit W).read (X.leak f Y) ≤
    p.owe p' 0 + (V.jointUnit W).read (X'.leak f Y') + q'.owe q 0 := by
  let J := V.jointUnit W
  obtain ⟨_,r,l⟩ := (x.over x').shrink J (X.over_nonneg X') (le_max_left ..)
  obtain ⟨_,s,k⟩ := (y'.over y).shrink J (Y'.over_nonneg Y) (le_max_right ..)
  exact (Reads.le ⟨small_leak f x.fits y.fits,rfl⟩
    ((r.add ⟨small_leak f x'.fits y'.fits,rfl⟩).add s)
    (X.leak_triangle f Y X' Y')).trans (add_le_add (add_le_add l le_rfl) k)

private theorem leak_eq' (x : V.Projects X p) (y : W.Projects Y q)
    (x' : V.Projects X' p) (y' : W.Projects Y' q) :
    (V.jointUnit W).read (X.leak f Y) = (V.jointUnit W).read (X'.leak f Y') := by
  have h := leak_triangle' f x y x' y'
  have k := leak_triangle' f x' y' x y
  simp at h k; exact le_antisymm h k

end Obj

def Pt.leak (p : V.Pt) (f : V.carrier ⟶ₕ W.carrier) (q : W.Pt) :=
  (V.jointUnit W).read (p.lift_raw.choose.leak f q.lift_raw.choose)

namespace Obj

variable {p : V.Pt} {q : W.Pt}

theorem Projects.leak (x : V.Projects X p) (f : V.carrier ⟶ₕ W.carrier) (y : W.Projects Y q) :
    (V.jointUnit W).Reads (X.leak f Y) (p.leak f q) :=
  ⟨small_leak f x.fits y.fits, leak_eq' f x y p.lift_raw.choose_spec q.lift_raw.choose_spec⟩

theorem Projects.leak_left (x : V.Projects X p) (f : V.carrier ⟶ₕ W.carrier)
    (y : W.Projects Y q) (e : V.unit = W.unit) :
    V.Reads (X.leak f Y) (p.leak f q) :=
  (x.leak f y).move V (max_eq_left e.ge).symm

theorem leak_project (f : V.carrier ⟶ₕ W.carrier) {hx : X.Fits g} {hy : Y.Fits g} :
    (V.project X hx).leak f (W.project Y hy) = (V.jointUnit W).read (X.leak f Y) :=
  ((V.projects_project X hx).leak f (W.projects_project Y hy)).2.symm

end Obj

namespace Pt

@[legal] theorem legal_leak : Legal (@leak G g κ C) := by
  legal_intro I v lv w lw p lp f lf q lq
  obtain ⟨x,lx,hx,rfl⟩ := Obj.projects lp.asLegal
  obtain ⟨y,ly,hy,rfl⟩ := Obj.projects lq.asLegal
  simp only [Obj.leak_project]
  apply plot_iff_legal.mpr
  change Legal (fun i => ((v i).jointUnit (w i)).read' _
    (Obj.small_leak (f i) (hx i) (hy i)))
  legal

variable (p : V.Pt) (f : V.carrier ⟶ₕ W.carrier) (q : W.Pt) (p' : V.Pt) (q' : W.Pt)

@[cash_rule rhs, trop_trigger leak]
theorem leak_nonneg : 0 ≤ p.leak f q := by
  obtain ⟨P,hp⟩ := p.lift_raw
  obtain ⟨Q,hq⟩ := q.lift_raw
  exact (hp.leak f hq).nonneg (Flag.leak_nonneg ..)

theorem leak_triangle :
    p.leak f q ≤ p.owe p' 0 + p'.leak f q' + q'.owe q 0 := by
  obtain ⟨P,hp⟩ := p.lift_raw
  obtain ⟨Q,hq⟩ := q.lift_raw
  obtain ⟨P',hp'⟩ := p'.lift_raw
  obtain ⟨Q',hq'⟩ := q'.lift_raw
  rw [← (hp.leak f hq).2, ← (hp'.leak f hq').2]
  exact Obj.leak_triangle' f hp hq hp' hq'

theorem leak_mono {p p' : V.Pt} {q q' : W.Pt}
    (l : p ≤ p') (k : q' ≤ q) : p.leak f q ≤ p'.leak f q' := by
  refine (p.leak_triangle f q p' q').trans ?_
  rw [show p.owe p' 0 = 0 by simpa, show q'.owe q 0 = 0 by simpa]; simp

@[simp] theorem leak_id : p.leak (Hom.id V.carrier) p' = p.owe p' 0 := by
  obtain ⟨P,hp⟩ := p.lift_raw
  obtain ⟨P',hp'⟩ := p'.lift_raw
  exact (hp.leak_left _ hp' rfl).eq (hp.over hp') Flag.leak_id

@[simp] theorem leak_zero : p.leak 0 q = 0 := by
  obtain ⟨P,hp⟩ := p.lift_raw
  obtain ⟨Q,hq⟩ := q.lift_raw
  exact (hp.leak _ hq).eq (Obj.reads_zero _) (Flag.leak_zero ..)

@[simp] theorem leak_neg : p.leak (-f) q = p.leak f q := by
  obtain ⟨P,hp⟩ := p.lift_raw
  obtain ⟨Q,hq⟩ := q.lift_raw
  exact (hp.leak _ hq).eq (hp.leak _ hq) (Flag.leak_neg ..)

theorem leak_add (f') :
    p.leak (f + f') q ≤ p.leak f q + p.leak f' q := by
  obtain ⟨P,hp⟩ := p.lift_raw
  obtain ⟨Q,hq⟩ := q.lift_raw
  exact (hp.leak _ hq).le ((hp.leak f hq).add (hp.leak f' hq)) (Flag.leak_add ..)

theorem leak_comp_le (k : W.carrier ⟶ₕ U.carrier) (r : U.Pt)
    (l : W.unit ≤ max V.unit U.unit) :
    p.leak (k.comp f) r ≤ p.leak f q + q.leak k r := by
  obtain ⟨P,hp⟩ := p.lift_raw
  obtain ⟨Q,hq⟩ := q.lift_raw
  obtain ⟨R,hr⟩ := r.lift_raw
  obtain ⟨_,a,b⟩ := (hp.leak f hq).shrink (V.jointUnit U) (Flag.leak_nonneg ..)
    (max_le (le_max_left ..) l)
  obtain ⟨_,c,d⟩ := (hq.leak k hr).shrink (V.jointUnit U) (Flag.leak_nonneg ..)
    (max_le l (le_max_right ..))
  exact ((hp.leak _ hr).le (a.add c) (Flag.leak_comp ..)).trans (add_le_add b d)

theorem leak_comp (k : W.carrier ⟶ₕ U.carrier) (r : U.Pt)
    (e : V.unit = W.unit := by rfl) :
    p.leak (k.comp f) r ≤ p.leak f q + q.leak k r :=
  p.leak_comp_le f q k r (e.ge.trans (le_max_left ..))

theorem leak_sort :
    (p ⊓ p').leak f (q ⊓ q') + (p ⊔ p').leak f (q ⊔ q') ≤
    p.leak f q + p'.leak f q' := by
  obtain ⟨P,hp⟩ := p.lift_raw
  obtain ⟨Q,hq⟩ := q.lift_raw
  obtain ⟨P',hp'⟩ := p'.lift_raw
  obtain ⟨Q',hq'⟩ := q'.lift_raw
  exact (((hp.inf hp').leak f (hq.inf hq')).add ((hp.sup hp').leak f (hq.sup hq'))).le
    ((hp.leak f hq).add (hp'.leak f hq')) (Flag.leak_sort ..)

theorem leak_add_add :
    (p+p').leak f (q+q') ≤ p.leak f q + p'.leak f q' := by
  obtain ⟨P,hp⟩ := p.lift_raw
  obtain ⟨Q,hq⟩ := q.lift_raw
  obtain ⟨P',hp'⟩ := p'.lift_raw
  obtain ⟨Q',hq'⟩ := q'.lift_raw
  exact ((hp.add hp').leak f (hq.add hq')).le ((hp.leak f hq).add (hp'.leak f hq'))
    (Flag.leak_add_add ..)

variable (a : g.R)

@[simp] theorem leak_const : (V.const a).leak f (W.const a) = 0 := by
  have e : g.Tiny (a.val - a.val) := by rtrop
  have m := V.up_val a
  exact ((Obj.Projects.const V e m).leak f (Obj.Projects.const W e m)).eq
    (Obj.reads_zero _) (Flag.leak_const ..)

@[simp] theorem leak_zero_zero : (0 : V.Pt).leak f (0 : W.Pt) = 0 := leak_const f 0

@[simp] theorem leak_shift : (p.shift a).leak f (q.shift a) = p.leak f q := by
  obtain ⟨P,hp⟩ := p.lift_raw
  obtain ⟨Q,hq⟩ := q.lift_raw
  have e : g.Tiny (a.val - a.val) := by rtrop
  have m := V.up_val a
  exact ((hp.shift e m).leak f (hq.shift e m)).eq (hp.leak f hq) (Flag.leak_shift ..)

theorem leak_clip : (p.clip a).leak f (q.clip a) ≤ p.leak f q := by
  obtain ⟨P,hp⟩ := p.lift_raw
  obtain ⟨Q,hq⟩ := q.lift_raw
  have e : g.Tiny (a.val - a.val) := by rtrop
  have m := V.up_val a
  exact ((hp.clip e m).leak f (hq.clip e m)).le (hp.leak f hq) (Flag.leak_clip ..)

@[simp] theorem leak_smul : (a • p).leak f (a • q) = max a 0 * p.leak f q := by
  obtain ⟨P,hp⟩ := p.lift_raw
  obtain ⟨Q,hq⟩ := q.lift_raw
  have e : g.Tiny (a.val - a.val) := by rtrop
  have m := V.up_val a
  exact ((hp.scale e m).leak f (hq.scale e m)).eq
    ((hp.leak f hq).mul (by rtrop [V.le])) (Flag.leak_scale ..)

theorem leak_seg {a : g.R} (l : 0 ≤ a) (u : a ≤ 1) :
    (p.seg p' a).leak f (q.seg q' a) ≤ (1-a)*p.leak f q + a*p'.leak f q' := by
  unfold seg; rw [max_eq_left l, min_eq_left u]
  refine (leak_add_add ..).trans ?_
  rw [leak_smul,leak_smul,max_eq_left l,max_eq_left (sub_nonneg.mpr u)]

end Pt
end OAI.NumberTheory.RankCircuits.Arena
