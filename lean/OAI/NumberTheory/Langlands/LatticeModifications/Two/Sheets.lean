module

public import OAI.NumberTheory.Langlands.LatticeModifications.Two.Geometry
public import OAI.NumberTheory.Langlands.LatticeModifications.Euler.Point
public import OAI.NumberTheory.Langlands.LatticeModifications.Two.Fixed
public import OAI.NumberTheory.Langlands.LatticeModifications.Euler.Nil
import OAI.NumberTheory.Langlands.GrassDuality
import OAI.NumberTheory.Langlands.AG.Projective

/-!
# Two basic stages

A choice of V below U (minus) or S above U (plus) is projection of
a projective bundle. Hyperplane class is respectively the line U/V
or the negative of S/U.
-/

@[expose] public section
noncomputable section
open CategoryTheory Function
namespace OAI.NumberTheory.Langlands.LatticeModifications.Two
open AG Space

variable {k : Type} [Field k] {A B C : CommAlgCat.{0} k}
    {q n i j l : ℕ}
    {X Y Z : Space k} {d : ℕ} {x : Pic Y} {f : Y ⟶ X}

def Stage (f : Y ⟶ X) (d : ℕ) (x : Pic Y) : Prop :=
  ∃ (E : QC X) (g : Y ⟶ ProjB E), E.HasRank (d+1) ∧ IsIso g ∧ g ≫ Grass.π E 1 = f ∧
    Pic.pull g (ProjB.O1 E).cls = x

namespace Stage

lemma of_iso (h : Stage f d x) (i : Z ⟶ Y) [IsIso i] :
    Stage (i ≫ f) d (Pic.pull i x) := by
  obtain ⟨E,g,hr,hi,rfl,rfl⟩ := h
  exact ⟨E,i ≫ g,hr,inferInstance,Category.assoc ..,Pic.pull_comp ..⟩

private lemma of_quot {s : ℕ} {E : QC X} (hr : E.HasRank (d+1)) (hs : s = 1)
    (g : Y ⟶ Grass E s) [IsIso g] (L : QC.Line Y)
    (e : (QC.pull g).obj (Grass.Q E s) ≅ L.sheaf) :
    Stage (g ≫ Grass.π ..) d L.cls := by
  subst s
  exact ⟨E,g,hr,inferInstance,rfl,QC.Line.cls_eq (L := (ProjB.O1 E).pull g) e⟩


private lemma of_sub (E : Bund X) (hr : E.obj.HasRank (d+1)) (g : Y ⟶ Grass E.obj d)
    [IsIso g] (L : QC.Line Y) (e : L.sheaf ≅ (QC.pull g).obj (Grass.K E.obj d)) :
    Stage (g ≫ Grass.π ..) d (-L.cls) := by
  refine ⟨_,g ≫ (Grass.duality E hr).hom,hr.dual,inferInstance,
    by rw [Category.assoc, Grass.duality_hom_π],?_⟩
  let K : QC.Line (Grass E.obj d) := ⟨Grass.K _ _,by simpa using Grass.hasRank_K d hr⟩
  have p : Pic.pull (Grass.duality E hr).hom (ProjB.O1 _).cls = - K.cls := by
    rw [Pic.pull_cls, ← QC.Line.cls_dual]
    exact QC.Line.cls_eq (Grass.dualityQuotient E hr)
  have q : L.cls = Pic.pull g K.cls := by rw [Pic.pull_cls]; exact QC.Line.cls_eq e
  rw [Pic.pull_comp,p,map_neg,q]

lemma below (hi : i < n) (a : X ⟶ Plane k n i) :
    Stage (Nest.π bottom a (i+1)) (n-i-1)
      (Nest.second bottom a (i+1)).line.cls := by
  have b := Below.bot a
  have := Nest.isIso _ b (Nat.le_succ _)
  exact of_quot (show b.piece.HasRank (n-i-1+1) from
      (show n-i-1+1 = n-i by omega).symm ▸ b.rank)
    (Nat.add_sub_cancel_left i 1) (Nest.grass _ b) _ (Nest.quotientIso _ b)

lemma above (a : X ⟶ Plane k n (i+1)) :
    Stage (Nest.π a whole i) i
      (-(Nest.first a whole i).line.cls) := by
  have b := Below.top a
  have := Nest.isIso _ b (Nat.zero_le i)

  let e := asIso (Nest.toK i b)
  exact of_sub ⟨b.piece,b.rank.isBundle⟩ b.rank
    (Nest.grass _ b) _ e

structure Height (X : Space k) (d : ℕ) : Prop where
  tower : Tower (toPt X) d
  pt : Nonempty X.Pt

variable [AmpleAPI]

lemma ptHeight : Height (pt k) 0 :=
  ⟨Tower.id (ProjMap.of_isIso (𝟙 _)), ⟨point (X := pt k) (A := baseAlg k) () ⊥⟩⟩

lemma Height.model (h : Height X d) : Model X d := by
  have c : Cut (toPt X) (toPt X) (𝟙 X) :=
    ⟨rfl,(fun e => e),fun x _ => ⟨x,rfl⟩⟩
  have := h.pt
  exact c.model h.tower ptHeight.tower.projective.proper.separated
    (fun _ _ => ⟨(),rfl,fun _ _ => rfl⟩)

variable [Grass.API]

lemma height (h : Stage f d x) {n} (ht : Height X n) : Height Y (n+d) := by
  obtain ⟨E,g,hr,hi,rfl,rfl⟩ := h
  obtain ⟨z⟩ := ht.pt
  obtain ⟨y,_⟩ := Grass.surjective_π hr (Nat.succ_pos d) z
  have t := (ht.tower.grass hr 1).of_iso g
  rw [Nat.add_sub_cancel, one_mul] at t
  exact ⟨t, ⟨ptMap (inv g) y⟩⟩


lemma overPt {f : Y ⟶ pt k} (h : Stage f d x) : Height Y d := by
  simpa using h.height ptHeight

open Euler

variable [HigherAPI] [PBPushAPI]

omit [AmpleAPI] in
lemma hyper (h : Stage f d x) (hp : Proper (toPt X)) (a : R X)
    {m} (hm : m ≤ d) :
    deg Y (bc f a * c x ^ m) = deg X a := by
  obtain ⟨E,g,hr,hi,rfl,rfl⟩ := h
  rw [bc_comp,← bc_c, ← map_pow, ← map_mul,
    deg_iso ((prop_proj hr).comp hp), deg_hyper hr hp _ (Nat.lt_succ_of_le hm)]

lemma one {f : Y ⟶ pt k} (h : Stage f d x) :
    deg Y (c x ^ d) = 1 := by
  have e := h.hyper ptHeight.tower.projective.proper 1 le_rfl
  simpa [deg_point] using e

end Stage
end OAI.NumberTheory.Langlands.LatticeModifications.Two

end
end

/-! # Stages on rational pieces -/

@[expose] public section
noncomputable section
open CategoryTheory Function
namespace OAI.NumberTheory.Langlands.LatticeModifications.Two
open AG Space

variable {k : Type} [Field k] {A B C : CommAlgCat.{0} k}
    {q n i j : ℕ}
    {X Y : Space k}

lemma Below.cls_congr {a a' : X ⟶ Plane k n (i+1)} {b b' : X ⟶ Plane k n i}
    (h : Below a b) (h' : Below a' b') (ea : a = a') (eb : b = b') :
    h.line.cls = h'.line.cls := by subst a'; subst b'; rfl

namespace Sheets
open Fixed
variable [Power k q]

lemma ff (a : X ⟶ Plane k n i) (r : Rational k q n i) (x : (piece a r).space A) :
    (F q).app (a.app x.val) = a.app x.val := ((into a r).app x).property

section
variable (r : Rational k q n i)
abbrev lo := piece (um (q := q)) r

def hl : Pic (lo r).space := Pic.pull (lo r).ι Am

lemma left_eq (b : Letter) : Pic.pull (lo r).ι (left b).cls = hl r := by
  cases b
  · rfl
  exact Below.cls_congr (inF.pre (lo r).ι) (inU.pre (lo r).ι) rfl
    (Space.hom_ext (fun _ x => ff _ r x))

abbrev base : pt k ⟶ Plane k n i := Fixed.const r

lemma lower (hi : i < n) : Stage (toPt _) (n-i-1) (hl r) := by
  let g : (lo r).space ⟶ Nest bottom (base r) (i+1) := {
    app x := ⟨(),v.app x.val,bot_le, (inU x.val).trans (le_of_eq
      (congrArg QuotientPoint.kernel ((piece_cut um r).eq_app x)))⟩
    naturality _ _ := rfl
  }
  have : IsIso g := by
    rw [Space.isIso_iff_bijective]
    intro A
    constructor
    · intro x y e
      exact Subtype.ext (Subtype.ext (Prod.ext
        ((piece_cut um r).eq_app x |>.trans ((piece_cut um r).eq_app y).symm)
        (congrArg (Nest.mid ..).app e)))
    · rintro ⟨b,V,_,h⟩
      have f : (F q).app ((base r).app b) = (base r).app b := fix_const ..
      have s : V.kernel ≤ ((F q).app ((base r).app b)).kernel := by rwa [f]
      exact ⟨⟨⟨((base r).app b,V),h,s⟩,rfl⟩,rfl⟩
  have e : hl r = Pic.pull g (Nest.second bottom (base r) (i+1)).line.cls :=
    Below.cls_congr (inU.pre (lo r).ι) ((Nest.second ..).pre g) rfl
      (piece_cut um r).eq
  rw [e]
  exact (Stage.below hi (base r)).of_iso g

end

variable (r : Rational k q n (i+1))
abbrev hi := piece (up (q := q)) r

def hr : Pic (hi r).space := Pic.pull (hi r).ι Bp

lemma right_eq (b : Letter) : Pic.pull (hi r).ι (right b).cls = hr r := by
  cases b
  · exact Below.cls_congr (hasF.pre (hi r).ι) (hasU.pre (hi r).ι)
      (Space.hom_ext (fun _ x => ff _ r x)) rfl
  · rfl


lemma upper : Stage (toPt _) i (-hr r) := by
  let g : (hi r).space ⟶ Nest (base r) whole i := {
    app x := ⟨(),s.app x.val, le_trans (le_of_eq
      (congrArg QuotientPoint.kernel ((piece_cut up r).eq_app x).symm)) (hasU x.val), le_top⟩
    naturality _ _ := rfl
  }
  have : IsIso g := by
    rw [Space.isIso_iff_bijective]
    intro A
    constructor
    · intro x y e
      exact Subtype.ext (Subtype.ext (Prod.ext
        ((piece_cut up r).eq_app x |>.trans ((piece_cut up r).eq_app y).symm)
        (congrArg (Nest.mid ..).app e)))
    · rintro ⟨b,S,h,_⟩
      have f : (F q).app ((base r).app b) = (base r).app b := fix_const ..
      have v : ((F q).app ((base r).app b)).kernel ≤ S.kernel := by rwa [f]
      exact ⟨⟨⟨((base r).app b,S),h,v⟩,rfl⟩,rfl⟩
  have e : hr r = Pic.pull g (Nest.first (base r) whole i).line.cls :=
    Below.cls_congr (hasU.pre (hi r).ι) ((Nest.first ..).pre g)
      (piece_cut up r).eq rfl
  rw [e, ← map_neg]
  exact (Stage.above (base r)).of_iso g


abbrev both := piece (gu (q := q)) r

def l : (both r).space ⟶ (lo r).space :=
  (lo r).lift ((both r).ι ≫ gm) (fun x => x.property)

def t : (both r).space ⟶ (hi r).space :=
  (hi r).lift ((both r).ι ≫ gp) (fun x => x.property)

def cl := Pic.pull (l r) (hl r)
def cr := Pic.pull (t r) (hr r)

lemma cl_eq (b : Letter) : Pic.pull (both r).ι (Change.L b).cls = cl r :=
  congrArg (Pic.pull (l r)) (left_eq r b)

lemma cr_eq (b : Letter) : Pic.pull (both r).ι (Change.R' b).cls = cr r :=
  congrArg (Pic.pull (t r)) (right_eq r b)

lemma l_stage : Stage (l r) i (-cr r) := by
  let a := (lo r).ι ≫ um
  let g : (both r).space ⟶ Nest a whole i := {
    app x := ⟨(l r).app x, x.1.1.2,x.1.2.1,le_top⟩
    naturality _ _ := rfl
  }
  have : IsIso g := by
    rw [Space.isIso_iff_bijective]
    intro A
    constructor
    · intro x y e
      have p := congrArg (fun z => (lo r).ι.app (NestPt.base z)) e
      exact Subtype.ext (Subtype.ext (Prod.ext p (congrArg (Nest.mid ..).app e)))
    · rintro ⟨b,S,h,_⟩
      have f : (F q).app (a.app b) = a.app b := ff um r b
      have v : ((F q).app (a.app b)).kernel ≤ S.kernel := by rwa [f]
      exact ⟨⟨⟨(b.val,S),h,v⟩,b.property⟩,rfl⟩

  have v := (Stage.above a).of_iso g
  rw [map_neg] at v
  exact v

lemma t_stage (h : i+1 < n) : Stage (t r) (n-(i+1)-1) (cl r) := by
  let a := (hi r).ι ≫ up
  let g : (both r).space ⟶ Nest bottom a (i+1+1) := {
    app x := ⟨(t r).app x, v.app (gm.app x.val),bot_le,inU (gm.app x.val)⟩
    naturality _ _ := rfl
  }
  have : IsIso g := by
    rw [Space.isIso_iff_bijective]
    intro A
    constructor
    · intro x y e
      have p := congrArg (fun z => (hi r).ι.app (NestPt.base z)) e
      exact Subtype.ext (Subtype.ext (Prod.ext
        (Subtype.ext (Prod.ext (congrArg up.app p) (congrArg (Nest.mid ..).app e)))
        (congrArg s.app p)))
    · rintro ⟨b,V,_,w⟩
      have f : (F q).app (a.app b) = a.app b := ff up r b
      have z : V.kernel ≤ ((F q).app (a.app b)).kernel := by rwa [f]
      exact ⟨⟨⟨(⟨(a.app b,V),w,z⟩,s.app b.val),b.val.property⟩,b.property⟩,rfl⟩
  exact (Stage.below h a).of_iso g


variable [AmpleAPI] [Grass.API]

lemma model (h : i+1 < n) : Model (both r).space (n-2) := by
  rw [show n-2 = i + (n-(i+1)-1) by omega]
  exact ((t_stage r h).height (upper r).overPt).model

variable [IsAlgClosed k]

lemma dense (h : i+1 < n) :
    Dense (fixedPts q (gu (k := k) (n := n) (q := q) (i := i+1)))ᶜ :=
  Fixed.dense _ (by omega) (model_graph (by omega) h) (fun r => model r h)

lemma dense_minus (h : i+1 < n) :
    Dense (fixedPts q (um (k := k) (n := n) (q := q) (i := i+1)))ᶜ :=
  Fixed.dense _ (by omega) (model_minus h) (fun r => (lower r h).overPt.model)

lemma dense_plus (h : i+1 < n) :
    Dense (fixedPts q (up (k := k) (n := n) (q := q) (i := i+1)))ᶜ :=
  Fixed.dense _ (by omega) (model_plus (by omega) h.le) (fun r => (upper r).overPt.model)

end Sheets
end OAI.NumberTheory.Langlands.LatticeModifications.Two

end
end

/-!
# Evaluation on sheets

When degrees on each factor equal their dimensions, get 1 per
factor (up to signs); if one is too low, forget that factor first
and get vanishing from the other.
-/

@[expose] public section
noncomputable section
open CategoryTheory Function
namespace OAI.NumberTheory.Langlands.LatticeModifications.Two
open AG Space

variable {k : Type} [Field k] {A B C : CommAlgCat.{0} k}
    {q n i j : ℕ}
    {X Y : Space k} {d u : ℕ}
open Euler

lemma Model.proper {d} [AmpleAPI] (h : Model X d) : Proper (toPt X) :=
  h.projective.proper

lemma Model.pd [AmpleAPI] (h : Model X d) : ProperDim X d :=
  ⟨h.proper,h.dim.le⟩

open Finset in
lemma split {M : Type*} [CommMonoid M] {s : Finset ℕ} (h : range u ⊆ s)
    (x y : M) :
    ∏ i ∈ s, (if i < u then x else y) = x ^ u * y ^ (#s - u) := by
  have a : {i ∈ s | i < u} = range u := by
    ext i; simpa only [mem_filter, mem_range, and_iff_right_iff_imp] using
      (show i < u → i ∈ s from fun e => h (mem_range.mpr e))
  have b : {i ∈ s | ¬i < u} = s \ range u := by ext; simp
  rw [prod_ite,a,b,prod_const,prod_const,card_sdiff_of_subset h,card_range]

namespace Sheets

variable [AmpleAPI] [HigherAPI] [ProperAPI] [GLengthExact k]

lemma zero (h : Model X d) (hi : d < i) (x : Pic X) :
    deg X (c x ^ i) = 0 :=
  deg_vanish h.pd (Ideal.pow_le_pow_right hi (Ideal.pow_mem_pow (c_mem _) _))


lemma sign (h : Model X d) (x y : Pic X) (hd : i+j = d) :
    deg X (c x ^ i * c y ^ j) = (-1)^i * deg X (c (-x) ^ i * c y ^ j) := by
  subst d
  have p : Same 1 (c x) ((-1 : ℝ) • c (-x)) := by
    refine ⟨(c_same x).left, ?_⟩
    simpa using (c_same_add x (-x)).symm.diff
  have s := (p.pow i).mul ((c_same y).pow j)
  rw [mul_one,mul_one] at s
  rw [s.deg_eq h.pd, smul_pow, smul_mul_assoc, map_smul, smul_eq_mul]

variable [Grass.API] [Power k q] [PBPushAPI]

lemma eval (h : i+1 < n) (r : Rational k q n (i+1)) (hd : j+u = n-2) :
    deg _ (c (cr r) ^ j * c (cl r) ^ u) = if j = i then (-1)^i else 0 := by
  rw [sign (model r h) _ _ hd]
  by_cases e : j < i
  · have P := (lower r h).overPt.model
    rw [mul_comm (c _ ^ _), cl, ← bc_c, ← map_pow,
      (l_stage r).hyper P.proper _ e.le,
      zero P (by omega),mul_zero, ite_eq_right e.ne]
  have P := (upper r).overPt.model
  rw [cr, ← map_neg, ← bc_c, ← map_pow,
    (t_stage r h).hyper P.proper _ (by omega)]
  split
  · subst j; rw [(upper r).one,mul_one]
  · rw [zero P (by omega),mul_zero]


open Finset in
lemma value (h : i+1 < n) (u j : ℕ) (hj : j < n-1) (r : Rational k q n (i+1)) :
    Change.term k q n i u j r = if j = i then (-1)^i else 0 := by
  let s := (range (n-1)).erase j
  have hs : range j ⊆ s := by
    intro a ha
    have := mem_range.mp ha
    exact mem_erase.mpr ⟨this.ne, mem_range.mpr (this.trans hj)⟩
  have d : j+(#s-j) = n-2 := by
    rw [show #s = _ from card_erase_of_mem (mem_range.mpr hj), card_range]; omega
  unfold Change.term
  dsimp only
  rw [← eval h r d, ← split hs, map_prod]
  refine congrArg (deg _) (prod_congr rfl (fun a _ => ?_))
  rw [bc_c]
  change c (Pic.pull (both r).ι _) = _
  by_cases e : a < j
  · rw [ite_eq_left e, ite_eq_left e, cr_eq]
  · rw [ite_eq_right e, ite_eq_right e, cl_eq]


omit [ProperAPI] [GLengthExact k] in
lemma initial (u : ℕ) (hu : u < n) : dminus k q n 0 u = 1 := by
  let r : Rational k q n 0 := ⟨topPt,eq_top _⟩
  have iso : IsIso (lo r).ι := by
    rw [Space.isIso_iff_bijective]
    exact fun A => ⟨fun _ _ e => Subtype.ext e,
      fun x => ⟨⟨x,(eq_top _).trans (eq_top _).symm⟩,rfl⟩⟩
  have h : 0 < n := by omega
  rw [dminus, ← deg_iso (model_minus h).proper (lo r).ι, map_mul, map_pow,
    map_pow, bc_c,bc_c, Am,Bm,left_eq,left_eq, ← pow_add,
    show u+(n-1-u) = n-1 by omega]
  exact (lower r h).one

lemma last (u : ℕ) (hu : u < n) : dplus k q n n u = (-1)^(n-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  let r : Rational k q (n+1) (n+1) := ⟨bottomPt,eq_bottom _⟩
  have iso : IsIso (hi r).ι := by
    rw [Space.isIso_iff_bijective]
    exact fun A => ⟨fun _ _ e => Subtype.ext e,
      fun x => ⟨⟨x,(eq_bottom _).trans (eq_bottom _).symm⟩,rfl⟩⟩
  rw [dplus,Nat.succ_eq_add_one,Nat.add_sub_cancel,
    ← deg_iso (model_plus (Nat.succ_pos n) le_rfl).proper (hi r).ι, map_mul, map_pow,
    map_pow, bc_c,bc_c, Ap,Bp,right_eq,right_eq, ← pow_add,
    show u+(n-u) = n by omega]

  have e := sign (upper r).overPt.model (hr r) 0 (Nat.add_zero n)
  rwa [pow_zero,mul_one,mul_one,(upper r).one,mul_one] at e

end Sheets
end OAI.NumberTheory.Langlands.LatticeModifications.Two
