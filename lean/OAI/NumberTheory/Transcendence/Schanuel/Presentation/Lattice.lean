module

public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ArrowLaws
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Volume

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker

variable {ι : Type}

/-- The price, temperature and hub direction of a presentation, at index i. -/
@[implicit_reducible]
def Env.bell (W : Env ι) (i : ι) : VolumeData := ⟨W.t i, W.price i, W.side i⟩

/-- Total volume of a single presentation. -/
def PP.total {X : Type} [Fintype X] (p : PP X) (b : VolumeData) :=
  p.gen.total b - p.cond.total b

/-- Intensive volume, normalized per coordinate (0 on empty registers). -/
def PP.vol {X : Type} [Fintype X] (p : PP X) (b : VolumeData) :=
  p.total b / Fintype.card X

/-- Finite volume laws. -/
class Totals : Prop where
  pp (b : VolumeData) {X : Type} [Fintype X] (g : Gen X) :
    g.pp.total b = g.total b
  empty (b : VolumeData) {X : Type} [Fintype X] [IsEmpty X] (p : PP X) :
    p.total b = 0
  wire (b : VolumeData) (y : ℝ) (X : Type) [Fintype X] [Nonempty X] :
    (PP.wire y X).total b = 0
  reindex (b : VolumeData) {X Y : Type} [Fintype X] [Fintype Y] (p : PP X) (e : X ≃ Y) :
    (p.reindex e).total b = p.total b
  gl (b : VolumeData) {X : Type} [Fintype X] [DecidableEq X]
    (p : PP X) (M : Matrix X X ℂ) (h : Surj M) :
    (p.push M h).total b = p.total b + b.t * Real.log ‖M.det‖
  shift (b : VolumeData) {X : Type} [Fintype X] [DecidableEq X] (p : PP X) (s : ℝ) :
    (p.shift b.t s).total b = p.total b + s * Fintype.card X
  fiber (b : VolumeData) {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (p : PP (X ⊕ Y)) :
    (p.push _ (Surj.fst X Y)).total b + p.fiber.total b = p.total b
  sigma (b : VolumeData) {I : Type} [Fintype I] [Nonempty I] {A : I → Type}
    [∀ i, Fintype (A i)] (p : ∀ i, PP (A i))
    {r : ℝ} (hr : ∀ i, (p i).portLayout.rad ≤ r) :
    |(PP.sigma p).total b - ∑ i, (p i).total b| ≤
      (∑ i, (p i).size) * r * Real.log (Fintype.card I)
  mono (b : VolumeData) {X : Type} [Fintype X] [DecidableEq X]
    {p q : PP X} {E : Matrix q.portLayout.port p.portLayout.port ℂ} {a : ℝ}
    (hc : Cost b.t p.portLayout q.portLayout E a) (h : p.Action q 1 E) :
    p.total b ≤ q.total b + (p.size + q.size) *
      (100 * (p.portLayout.rad + q.portLayout.rad + b.t + a))

open Filter

variable {W : Env ι} {d : Bulk ι} {X Y Z : Frame ι}

/-- Trimmed total volume (scaled by d). -/
def Rep.vol (p : Rep W d X) : RealGerm W.U :=
  trim W.U (fun i => (p.pp i).total (W.bell i) / d i)

/-- Adjoining M(p) to q costs nothing at scale d. -/
def Rep.Arrow (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) : Prop :=
  (p.merge q M).vol = q.vol

/-- Laws of volume needed for localization. -/
structure SoundAt (W : Env ι) (d : Bulk ι) : Prop where
  sum {X Y : Frame ι} (p : Rep W d X) (q : Rep W d Y) :
    (p.sum q).vol = p.vol + q.vol
  mono {X : Frame ι} {p q : Rep W d X} :
    p.Lit q 1 → p.vol ≤ q.vol
  defect {X Y : Frame ι} (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) :
    (p.merge q M).vol + (p.guardAlong q M).vol = p.vol + q.vol

/-- Assembly interface: literal calculus and volume laws. -/
class Sound : Prop extends Kit, Totals where
  valid {ι : Type} {W : Env ι} {d : Bulk ι} : SoundAt W d

namespace Rep

variable [Sound] {p p' : Rep W d X} {q q' : Rep W d Y}
  {r : Rep W d Z} {M : Mats Y X} {N : Mats Z Y}

lemma Lit.vol_le (h : p.Lit p' 1) : p.vol ≤ p'.vol :=
  Sound.valid.mono h

lemma arrow_guard_iff : p.Arrow q M ↔ (p.guardAlong q M).vol = p.vol := by
  unfold Arrow
  constructor <;> intro h <;> linarith only [h, Sound.valid.defect p q M]

lemma Arrow.extend (h : p.Arrow q M) :
    ∃ r, p.Lit r M ∧ q.Lit r 1 ∧ r.vol = q.vol :=
  ⟨_, lit_merge_left .., lit_merge_right .., h⟩

lemma Arrow.shrink (h : p.Arrow q M) :
    ∃ s : Rep W d X, s.Lit p 1 ∧ s.Lit q M ∧ s.vol = p.vol :=
  ⟨p.guardAlong q M, guardAlong_lit_left .., guardAlong_lit_right ..,
    arrow_guard_iff.mp h⟩

lemma Arrow.of_extend (hm : p.Lit q' M) (i : q.Lit q' 1) (hv : q'.vol ≤ q.vol) :
    p.Arrow q M :=
  le_antisymm ((merge_lit.mpr ⟨by simpa using hm, i⟩).vol_le.trans hv)
    (lit_merge_right p q M).vol_le

lemma Arrow.of_shrink (i : p'.Lit p 1) (hm : p'.Lit q M) (hv : p.vol ≤ p'.vol) :
    p.Arrow q M :=
  arrow_guard_iff.mpr (le_antisymm (guardAlong_lit_left p q M).vol_le
    (hv.trans (lit_guardAlong.mpr ⟨i,by simpa using hm⟩).vol_le))

lemma Lit.arrow (hm : p.Lit q M) : p.Arrow q M :=
  Arrow.of_extend hm (lit_one q) le_rfl

lemma Arrow.comp (hn : q.Arrow r N) (hm : p.Arrow q M) :
    p.Arrow r (fun i => N i * M i) := by
  obtain ⟨t,hn,j,vj⟩ := hn.extend
  obtain ⟨s,i,hm,vi⟩ := hm.shrink
  obtain ⟨s',i',l,vi'⟩ := (of_extend (hn.comp hm) j vj.le).shrink
  exact of_shrink (i'.post i) l (vi' ▸ vi.ge)

lemma arrow_one (p : Rep W d X) : p.Arrow p 1 :=
  (lit_one p).arrow

lemma Arrow.pre (h : p.Arrow q M) (i : p'.Arrow p 1) : p'.Arrow q M := by
  simpa using h.comp i

lemma Arrow.post (h : p.Arrow q M) (j : q.Arrow q' 1) : p.Arrow q' M := by
  simpa using j.comp h

lemma Arrow.vol_le (h : p.Arrow p' 1) : p.vol ≤ p'.vol := by
  obtain ⟨_,i,_,e⟩ := h.extend
  exact i.vol_le.trans e.le

lemma Arrow.symm (h : p.Arrow p' 1) (e : p'.vol ≤ p.vol) : p'.Arrow p 1 := by
  obtain ⟨_,i,j,v⟩ := h.extend
  exact of_extend j i (v.le.trans e)

lemma Arrow.cols {T : Mats Z X} (h : p.Arrow r T) (k : q.Arrow r N) :
    (p.sum q).Arrow r (fun i => fromCols (T i) (N i)) := by
  obtain ⟨_,h,i,v⟩ := h.extend
  obtain ⟨_,k,j,w⟩ := (k.post i.arrow).extend
  exact of_extend (lit_cols.mpr ⟨h.post j,k⟩) (i.post j) (w.trans v).le

lemma Arrow.rows {T : Mats Z X} (h : p.Arrow q M) (k : p.Arrow r T) :
    p.Arrow (q.sum r) (fun i => fromRows (M i) (T i)) := by
  obtain ⟨_,i,h,v⟩ := h.shrink
  obtain ⟨_,j,k,w⟩ := (k.pre i.arrow).shrink
  exact of_shrink (j.post i) (lit_rows.mpr ⟨h.pre j,k⟩) (w.trans v).ge

lemma arrow_rows {T : Mats Z X} :
    p.Arrow (q.sum r) (fun i => fromRows (M i) (T i)) ↔ p.Arrow q M ∧ p.Arrow r T := by
  refine ⟨fun h => ?_, fun h => h.1.rows h.2⟩
  obtain ⟨_,i,h,v⟩ := h.shrink
  obtain ⟨a,b⟩ := lit_rows.mp h
  exact ⟨.of_shrink i a v.ge, .of_shrink i b v.ge⟩

lemma arrow_cols {T : Mats Z X} :
    (p.sum q).Arrow r (fun i => fromCols (T i) (N i)) ↔ p.Arrow r T ∧ q.Arrow r N := by
  refine ⟨fun h => ?_, fun h => h.1.cols h.2⟩
  obtain ⟨_,h,i,v⟩ := h.extend
  obtain ⟨a,b⟩ := lit_cols.mp h
  exact ⟨.of_extend a i v.le, .of_extend b i v.le⟩

lemma push_arrow {hm : ∀ i, Surj (M i)} :
    (p.push Y M hm).Arrow r N ↔ p.Arrow r (fun i => N i * M i) := by
  refine ⟨fun h => h.comp (lit_push ..).arrow, fun h => ?_⟩
  obtain ⟨_,h,i,v⟩ := h.extend
  exact .of_extend (push_lit.mpr h) i v.le

lemma arrow_pull {hn : ∀ i, Inj (N i)} :
    p.Arrow (r.pull Y N hn) M ↔ p.Arrow r (fun i => N i * M i) := by
  refine ⟨fun h => (pull_lit ..).arrow.comp h, fun h => ?_⟩
  obtain ⟨_,i,h,v⟩ := h.shrink
  exact .of_shrink i (lit_pull.mpr h) v.ge

omit [Sound] in
lemma Arrow.rescale {e : Bulk ι} (h : p.Arrow q M) (s : W.Fits d e) :
    (p.rescale s).Arrow (q.rescale s) M :=
  s.trim_rescale (f := fun i => ((p.merge q M).pp i).total (W.bell i))
    (g := fun i => (q.pp i).total (W.bell i)) h

end Rep

/-! ## Localization -/

/-- Presented lattices, i.e. representatives modulo zero gap both ways. -/
def Lat (W : Env ι) (d : Bulk ι) (X : Frame ι) :=
  Quot (fun p q : Rep W d X => p.Arrow q 1 ∧ q.Arrow p 1)

/-- The lattice presented by a representative. -/
def Rep.lat (p : Rep W d X) : Lat W d X := Quot.mk _ p

namespace Lat

lemma exists_rep (x : Lat W d X) : ∃ p : Rep W d X, p.lat = x :=
  Quot.exists_rep x

/-- A representative, chosen arbitrarily. -/
def rep (x : Lat W d X) : Rep W d X := x.exists_rep.choose

@[simp] lemma rep_lat (x : Lat W d X) : x.rep.lat = x :=
  x.exists_rep.choose_spec

/-- The arrow relation. -/
def Arrow (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X) : Prop :=
  x.rep.Arrow y.rep M

instance : LE (Lat W d X) := ⟨fun x y => x.Arrow y 1⟩

@[simp] lemma arrow_one_iff (x y : Lat W d X) : x.Arrow y 1 ↔ x ≤ y := Iff.rfl

/-- Direct sum. -/
def sum (x : Lat W d X) (y : Lat W d Y) : Lat W d (X.sum Y) :=
  (x.rep.sum y.rep).lat

/-- Pushforward along a surjection. -/
def push (x : Lat W d X) (Y : Frame ι) (M : Mats Y X) (h : ∀ i, Surj (M i)) : Lat W d Y :=
  (x.rep.push Y M h).lat

/-- Pullback along an injection. -/
def pull (y : Lat W d Y) (X : Frame ι) (M : Mats Y X) (h : ∀ i, Inj (M i)) : Lat W d X :=
  (y.rep.pull X M h).lat

def rescale {e : Bulk ι} (x : Lat W d X) (s : W.Fits d e) : Lat W e X :=
  (x.rep.rescale s).lat

/-- Adjoin the image of x to y. -/
def merge (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X) : Lat W d Y :=
  (x.sum y).push Y _ (fun i => Surj.codiag (M i))

/-- Restrict x to those mapping to y. -/
def guardAlong (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X) : Lat W d X :=
  (x.sum y).pull X _ (fun i => Inj.graph (M i))

end Lat

variable [Sound]
  {M M' : Mats Y X} {N : Mats Z Y} {T : Mats Z X}
  {p p' : Rep W d X} {q : Rep W d Y} {r : Rep W d Z}
  {x x' : Lat W d X} {y y' : Lat W d Y} {z : Lat W d Z}

namespace Rep

lemma lat_eq : p.lat = p'.lat ↔ p.Arrow p' 1 ∧ p'.Arrow p 1 := by
  let s : Setoid (Rep W d X) :=
    ⟨fun a b => a.Arrow b 1 ∧ b.Arrow a 1, fun a => ⟨a.arrow_one,a.arrow_one⟩,
      And.symm, fun i j => ⟨i.1.post j.1,j.2.post i.2⟩⟩
  exact ⟨Quotient.exact (s := s) (a := p) (b := p'), Quotient.sound (s := s)⟩

lemma lat_arrow : p.lat.Arrow q.lat M ↔ p.Arrow q M := by
  obtain ⟨a,b⟩ := lat_eq.mp p.lat.rep_lat
  obtain ⟨c,d⟩ := lat_eq.mp q.lat.rep_lat
  unfold Lat.Arrow
  exact ⟨fun h => (h.pre b).post c, fun h => (h.pre a).post d⟩

lemma lat_le : p.lat ≤ p'.lat ↔ p.Arrow p' 1 := lat_arrow

lemma Lit.lat_arrow (h : p.Lit q M) : p.lat.Arrow q.lat M := Rep.lat_arrow.mpr h.arrow

lemma Lit.lat_le (h : p.Lit p' 1) : p.lat ≤ p'.lat := h.lat_arrow

end Rep

namespace Lat

instance : PartialOrder (Lat W d X) where
  le_refl x := x.rep.arrow_one
  le_trans _ _ _ := Rep.Arrow.post
  le_antisymm x y h k := by
    simpa using (Rep.lat_eq (p := x.rep) (p' := y.rep)).mpr ⟨h,k⟩

lemma Arrow.pre (h : x.Arrow y M) (i : x' ≤ x) : x'.Arrow y M :=
  Rep.Arrow.pre h i

lemma Arrow.post (h : x.Arrow y M) (j : y ≤ y') : x.Arrow y' M :=
  Rep.Arrow.post h j

lemma arrow_one (x : Lat W d X) : x.Arrow x 1 := x.rep.arrow_one
lemma arrow_zero (x : Lat W d X) (y : Lat W d Y) : x.Arrow y 0 :=
  (x.rep.lit_zero y.rep).arrow

lemma Arrow.comp (h : y.Arrow z N) (k : x.Arrow y M) :
    x.Arrow z (fun i => N i * M i) := Rep.Arrow.comp h k

lemma push_arrow {hm : ∀ i, Surj (M i)} :
    (x.push Y M hm).Arrow z N ↔ x.Arrow z (fun i => N i * M i) := by
  nth_rw 1 [← z.rep_lat]
  rw [push, Rep.lat_arrow, Rep.push_arrow]
  rfl

lemma arrow_pull {hn : ∀ i, Inj (N i)} :
    x.Arrow (z.pull Y N hn) M ↔ x.Arrow z (fun i => N i * M i) := by
  nth_rw 1 [← x.rep_lat]
  rw [pull, Rep.lat_arrow, Rep.arrow_pull]
  rfl

lemma arrow_rows :
    x.Arrow (y.sum z) (fun i => fromRows (M i) (T i)) ↔ x.Arrow y M ∧ x.Arrow z T := by
  nth_rw 1 [← x.rep_lat]
  rw [sum, Rep.lat_arrow, Rep.arrow_rows]
  rfl

lemma arrow_cols :
    (x.sum y).Arrow z (fun i => fromCols (T i) (N i)) ↔ x.Arrow z T ∧ y.Arrow z N := by
  nth_rw 1 [← z.rep_lat]
  rw [sum, Rep.lat_arrow, Rep.arrow_cols]
  rfl

lemma push_le {hm : ∀ i, Surj (M i)} : x.push Y M hm ≤ y ↔ x.Arrow y M := by
  rw [← arrow_one_iff, push_arrow]
  simp

lemma le_pull {hm : ∀ i, Inj (M i)} : x ≤ y.pull X M hm ↔ x.Arrow y M := by
  rw [← arrow_one_iff, arrow_pull]
  simp

lemma arrow_push (x : Lat W d X) (Y : Frame ι) (M : Mats Y X) (hm : ∀ i, Surj (M i)) :
    x.Arrow (x.push Y M hm) M := (push_le (hm := hm)).mp le_rfl

lemma pull_arrow (y : Lat W d Y) (X : Frame ι) (M : Mats Y X) (hm : ∀ i, Inj (M i)) :
    (y.pull X M hm).Arrow y M := (le_pull (hm := hm)).mp le_rfl

lemma Arrow.rows (h : x.Arrow y M) (k : x.Arrow z T) :
    x.Arrow (y.sum z) (fun i => fromRows (M i) (T i)) :=
  arrow_rows.mpr ⟨h,k⟩

lemma Arrow.cols (h : x.Arrow z T) (k : y.Arrow z N) :
    (x.sum y).Arrow z (fun i => fromCols (T i) (N i)) :=
  arrow_cols.mpr ⟨h,k⟩

lemma Arrow.add (h : x.Arrow y M) (k : x.Arrow y M') : x.Arrow y (M + M') := by
  simpa [fromCols_mul_fromRows] using!
    (h.cols k).comp (x.arrow_one.rows x.arrow_one)

lemma Arrow.neg (h : x.Arrow y M) : x.Arrow y (-M) := by
  have e : x.Arrow x (-1) := x.rep.lit_one.neg.arrow
  simpa using! h.comp e

lemma Arrow.congr (h : x.Arrow y M) (e : ∀ᶠ i in W.U, M i = M' i) : x.Arrow y M' := by
  obtain ⟨_,h,k,v⟩ := Rep.Arrow.extend h
  exact Rep.Arrow.of_extend (h.congr e) k v.le

lemma sum_le {z : Lat W d (X.sum Y)} :
    x.sum y ≤ z ↔ x.Arrow z (fun _ => fromRows 1 0) ∧ y.Arrow z (fun _ => fromRows 0 1) := by
  rw [← arrow_one_iff, ← arrow_cols]
  simp only [fromCols_fromRows_eq_fromBlocks, fromBlocks_one]
  rfl

lemma merge_arrow :
    (x.merge y M).Arrow z N ↔ x.Arrow z (fun i => N i * M i) ∧ y.Arrow z N := by
  simp only [merge, push_arrow, mul_fromCols, Matrix.mul_one, arrow_cols]

lemma arrow_guardAlong :
    x.Arrow (y.guardAlong z N) M ↔ x.Arrow y M ∧ x.Arrow z (fun i => N i * M i) := by
  simp only [guardAlong, arrow_pull, fromRows_mul, Matrix.one_mul, arrow_rows]

lemma merge_le : x.merge y M ≤ y' ↔ x.Arrow y' M ∧ y ≤ y' := by
  rw [← arrow_one_iff, merge_arrow]
  simp

lemma le_guardAlong : x' ≤ x.guardAlong y M ↔ x' ≤ x ∧ x'.Arrow y M := by
  rw [← arrow_one_iff, arrow_guardAlong]
  simp

instance : Lattice (Lat W d X) where
  sup x y := x.merge y 1
  inf x y := x.guardAlong y 1
  le_sup_left x y := ((merge_le (M := 1) (x := x) (y := y)).mp le_rfl).1
  le_sup_right x y := ((merge_le (M := 1) (x := x) (y := y)).mp le_rfl).2
  sup_le _ _ _ h k := merge_le.mpr ⟨h,k⟩
  inf_le_left x y := ((le_guardAlong (M := 1) (x := x) (y := y)).mp le_rfl).1
  inf_le_right x y := ((le_guardAlong (M := 1) (x := x) (y := y)).mp le_rfl).2
  le_inf _ _ _ h k := le_guardAlong.mpr ⟨h,k⟩

lemma merge_one (x x' : Lat W d X) : x.merge x' 1 = x ⊔ x' := rfl
lemma guardAlong_one (x x' : Lat W d X) : x.guardAlong x' 1 = x ⊓ x' := rfl

lemma sup_arrow : (x ⊔ x').Arrow y M ↔ x.Arrow y M ∧ x'.Arrow y M := by
  simp [← merge_one, merge_arrow]

lemma arrow_inf : x.Arrow (y ⊓ y') M ↔ x.Arrow y M ∧ x.Arrow y' M := by
  simp [← guardAlong_one, arrow_guardAlong]

lemma push_mono (h : x ≤ x') (Y : Frame ι) (M : Mats Y X) (hm : ∀ i, Surj (M i)) :
    x.push Y M hm ≤ x'.push Y M hm :=
  push_le.mpr ((x'.arrow_push ..).pre h)

lemma pull_mono (h : y ≤ y') (X : Frame ι) (M : Mats Y X) (hm : ∀ i, Inj (M i)) :
    y.pull X M hm ≤ y'.pull X M hm :=
  le_pull.mpr ((y.pull_arrow ..).post h)

lemma push_one (x : Lat W d X) :
    x.push X 1 (fun _ => Surj.one) = x :=
  eq_of_forall_ge_iff fun _ => push_le

lemma push_push (x : Lat W d X) (Y Z : Frame ι) (M : Mats Y X) (N : Mats Z Y)
    (hm : ∀ i, Surj (M i)) (hn : ∀ i, Surj (N i)) :
    (x.push Y M hm).push Z N hn =
      x.push Z _ (fun i => (hn i).mul (hm i)) :=
  eq_of_forall_ge_iff fun _ => by rw [push_le, push_arrow, push_le]

lemma push_congr {hm : ∀ i, Surj (M i)} {hm' : ∀ i, Surj (M' i)}
    (x : Lat W d X) (e : ∀ᶠ i in W.U, M i = M' i) :
    x.push Y M hm = x.push Y M' hm' :=
  eq_of_forall_ge_iff fun _ => by
    rw [push_le, push_le]
    exact ⟨fun h => h.congr e, fun h => h.congr (e.mono fun _ => Eq.symm)⟩

end Lat

namespace Rep

lemma push_lat (p : Rep W d X) (Y : Frame ι) (M : Mats Y X) (hm : ∀ i, Surj (M i)) :
    (p.push Y M hm).lat = p.lat.push Y M hm := by
  apply eq_of_forall_ge_iff
  rintro y
  obtain ⟨q,rfl⟩ := y.exists_rep
  rw [lat_le, push_arrow, Lat.push_le, lat_arrow]
  simp

lemma pull_lat (q : Rep W d Y) (X : Frame ι) (M : Mats Y X) (hm : ∀ i, Inj (M i)) :
    (q.pull X M hm).lat = q.lat.pull X M hm := by
  apply eq_of_forall_le_iff
  rintro x
  obtain ⟨p,rfl⟩ := x.exists_rep
  rw [lat_le, arrow_pull, Lat.le_pull, lat_arrow]
  simp

lemma sum_lat (p : Rep W d X) (q : Rep W d Y) :
    (p.sum q).lat = p.lat.sum q.lat := by
  apply eq_of_forall_ge_iff
  rintro z
  obtain ⟨r,rfl⟩ := z.exists_rep
  rw [Lat.sum_le, lat_arrow, lat_arrow, ← arrow_cols]
  simp only [fromCols_fromRows_eq_fromBlocks, fromBlocks_one, lat_le]
  rfl

lemma merge_lat (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) :
    (p.merge q M).lat = p.lat.merge q.lat M := by
  rw [merge, push_lat, sum_lat]
  rfl

lemma guardAlong_lat (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) :
    (p.guardAlong q M).lat = p.lat.guardAlong q.lat M := by
  rw [guardAlong, pull_lat, sum_lat]
  rfl

lemma rescale_lat {e : Bulk ι} (p : Rep W d X) (s : W.Fits d e) :
    (p.rescale s).lat = p.lat.rescale s := by
  obtain ⟨h,k⟩ := lat_eq.mp p.lat.rep_lat.symm
  exact lat_eq.mpr ⟨h.rescale s,k.rescale s⟩

lemma vol_lat_rep (p : Rep W d X) : p.lat.rep.vol = p.vol := by
  obtain ⟨h,k⟩ := lat_eq.mp p.lat.rep_lat
  exact le_antisymm h.vol_le k.vol_le

lemma vol_shift (p : Rep W d X) (s : ℝ) :
    (p.shift s).vol = p.vol + trim W.U (fun i => (s * X.dim i) / d i) := by
  rw [vol, vol, ← trim_add]
  congr 1
  ext i
  rw [shift_pp]
  exact (congrArg (· / d i) (Totals.shift (W.bell i) (p.pp i) s)).trans (add_div ..)

end Rep

namespace Lat

omit [Sound] in
def translate (x : Lat W d X) (s : ℝ) : Lat W d X :=
  x.push X _ (fun i => Surj.dilation (W.t i) s (X i))

theorem translate_lat (p : Rep W d X) (s : ℝ) :
    translate p.lat s = (p.shift s).lat :=
  (p.push_lat ..).symm

lemma translate_vol (x : Lat W d X) (s : ℝ) :
    (translate x s).rep.vol = x.rep.vol + trim W.U (fun i => (s * X.dim i) / d i) := by
  obtain ⟨p,rfl⟩ := x.exists_rep
  rw [translate_lat, Rep.vol_lat_rep, Rep.vol_lat_rep, Rep.vol_shift]

lemma defect_aux (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X) :
    (x.merge y M).rep.vol + (x.guardAlong y M).rep.vol = x.rep.vol + y.rep.vol := by
  obtain ⟨p,rfl⟩ := x.exists_rep
  obtain ⟨q,rfl⟩ := y.exists_rep
  simp only [← Rep.merge_lat, ← Rep.guardAlong_lat, Rep.vol_lat_rep]
  exact Sound.valid.defect ..

instance : ShiftedLattice.Ledger (Lat W d X) (RealGerm W.U) where
  vol x := x.rep.vol
  vol_strictMono := fun _ _ h =>
    lt_of_not_ge fun k => h.not_ge (Rep.Arrow.symm h.le k)
  vol_sup_add_vol_inf x y := defect_aux x y 1
  shift := translate
  shift_zero x := by
    rw [translate]
    exact (push_congr (hm' := fun _ => Surj.one) (M' := 1) x
      (.of_forall fun _ => dilation_zero ..)).trans (push_one x)
  shift_shift x s t := by
    unfold translate
    rw [push_push]
    exact push_congr x (.of_forall fun _ => dilation_comp ..)
  shift_mono_left _ := fun _ _ h => push_mono h ..
  shift_mono_right x := by
    obtain ⟨p,rfl⟩ := x.exists_rep
    intro s t h
    rw [translate_lat, translate_lat]
    exact (p.lit_shift h).lat_le
  vol_shift_sub x y s := by rw [translate_vol, translate_vol, add_sub_add_right_eq_sub]

open ShiftedLattice

lemma vol_shift (x : Lat W d X) (s : ℝ) :
    vol (shift x s) = vol x + trim W.U (fun i => (s * X.dim i) / d i) :=
  translate_vol ..

lemma shift_eq (x : Lat W d X) (s : ℝ) :
    shift x s = x.push X _ (fun i => Surj.dilation (W.t i) s (X i)) :=
  rfl

lemma defect (x : Lat W d X) (y : Lat W d Y) (M : Mats Y X) :
    vol (x.merge y M) + vol (x.guardAlong y M) = vol x + vol y :=
  defect_aux ..

lemma arrow_iff_merge_vol :
    x.Arrow y M ↔ vol (x.merge y M) = vol y := by
  have h : y ≤ x.merge y M := (merge_le.mp le_rfl).2
  constructor
  · intro ha
    rw [le_antisymm (merge_le.mpr ⟨ha,le_rfl⟩) h]
  · intro hv
    exact (merge_le.mp (eq_of_le_of_vol h hv.le).ge).1

end Lat

lemma Rep.shift_lat (p : Rep W d X) (s : ℝ) :
    (p.shift s).lat = ShiftedLattice.shift p.lat s :=
  (Lat.translate_lat ..).symm

lemma Rep.vol_lat (p : Rep W d X) : ShiftedLattice.vol p.lat = p.vol :=
  p.vol_lat_rep

namespace Lat

open ShiftedLattice

lemma vol_sum (x : Lat W d X) (y : Lat W d Y) :
    vol (x.sum y) = vol x + vol y := by
  obtain ⟨p,rfl⟩ := x.exists_rep
  obtain ⟨q,rfl⟩ := y.exists_rep
  simp only [← Rep.sum_lat, Rep.vol_lat]
  exact Sound.valid.sum ..

/-- Determinant rule. -/
lemma vol_gl (x : Lat W d X) (M : Mats X X) (h : ∀ i, Surj (M i)) :
    vol (x.push X M h) = vol x +
      trim W.U (fun i => (W.t i * Real.log ‖(M i).det‖) / d i) := by
  obtain ⟨p,rfl⟩ := x.exists_rep
  rw [← Rep.push_lat, Rep.vol_lat, Rep.vol_lat, Rep.vol, Rep.vol, ← trim_add]
  simp only [Rep.push_pp, Totals.gl, add_div]
  rfl

end Lat

/-- Lattices on a register, at the dimension scale of the register. -/
abbrev Floor (W : Env ι) (R : Reg ι) := Lat W R.bulk R

/-- Origin, the wire at vertical position zero. -/
def origin (W : Env ι) (R : Reg ι) : Floor W R :=
  (Rep.origin W R).lat

open ShiftedLattice
variable {R : Reg ι}

lemma Floor.vol_shift (x : Floor W R) (s : ℝ) :
    vol (shift x s) = vol x + algebraMap ℝ _ s := by
  rw [Lat.vol_shift]
  simp [mul_div_assoc, div_self (R.dim_pos _).ne']

lemma vol_floor_lat (p : Rep W R.bulk R) :
    vol p.lat = trim W.U (fun i => (p.pp i).vol (W.bell i)) :=
  p.vol_lat

lemma vol_origin (W : Env ι) (R : Reg ι) : vol (origin W R) = 0 := by
  rw [origin, Rep.vol_lat, Rep.vol]
  simp [Totals.wire]

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
