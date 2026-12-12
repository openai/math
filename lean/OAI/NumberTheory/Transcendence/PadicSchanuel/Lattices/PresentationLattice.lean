module

public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Basic
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ValuedPresentations
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.GeneratorVolume

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue

/-!
# The lattice of valued presentations

An arrow holds when adding the image of the source to the target preserves the
volume of the target. The volume-defect identity says equivalently that
restricting the source to the inverse image of the target preserves the volume
of the source. These two descriptions let us lift arrows to literal arrows by
enlarging the target or shrinking the source at equal volume.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.Lattice`.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation
variable [HasFullValueGroup]

open Tensor Matrix Classical
open scoped Kronecker

variable {ι : Type}

/-- The price, temperature and hub direction in a cloud, at index i. -/
@[implicit_reducible]
def ValuedEnvironment.bell (W : ValuedEnvironment ι) (i : ι) : ValuedVolumeData := ⟨W.t i, W.price i, W.side i⟩

/-- Total volume of a single presentation. -/
def PP.totalₚ {X : Type} [Fintype X] (p : PP X) (b : ValuedVolumeData) :=
  p.gen.totalₚ b - p.cond.totalₚ b

/-- Intensive volume, normalized per coordinate (0 on empty registers). -/
def PP.volₚ {X : Type} [Fintype X] (p : PP X) (b : ValuedVolumeData) :=
  p.totalₚ b / Fintype.card X

/-- Finite volume laws. -/
class ValuedVolumeLaws : Prop where
  pp (b : ValuedVolumeData) {X : Type} [Fintype X] (g : Gen X) :
    g.pp.totalₚ b = g.totalₚ b
  empty (b : ValuedVolumeData) {X : Type} [Fintype X] [IsEmpty X] (p : PP X) :
    p.totalₚ b = 0
  wire (b : ValuedVolumeData) (y : ℝ) (X : Type) [Fintype X] [Nonempty X] :
    (PP.wire y X).totalₚ b = 0
  reindex (b : ValuedVolumeData) {X Y : Type} [Fintype X] [Fintype Y] (p : PP X) (e : X ≃ Y) :
    (p.reindex e).totalₚ b = p.totalₚ b
  gl (b : ValuedVolumeData) {X : Type} [Fintype X] [DecidableEq X]
    (p : PP X) (M : Matrix X X ℂ) (h : Surj M) :
    (p.push M h).totalₚ b = p.totalₚ b + b.t * Real.log (ν M.det)
  shift (b : ValuedVolumeData) {X : Type} [Fintype X] [DecidableEq X] (p : PP X) (s : ℝ) :
    (p.shiftₚ b.t s).totalₚ b = p.totalₚ b + s * Fintype.card X
  fiber (b : ValuedVolumeData) {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (p : PP (X ⊕ Y)) :
    (p.push _ (Surj.fst X Y)).totalₚ b + p.fiber.totalₚ b = p.totalₚ b
  sigma (b : ValuedVolumeData) {I : Type} [Fintype I] [Nonempty I] {A : I → Type}
    [∀ i, Fintype (A i)] (p : ∀ i, PP (A i))
    {r : ℝ} (hr : ∀ i, (p i).portLayout.rad ≤ r) :
    |(PP.sigma p).totalₚ b - ∑ i, (p i).totalₚ b| ≤
      (∑ i, (p i).size) * r * Real.log (Fintype.card I)
  mono (b : ValuedVolumeData) {X : Type} [Fintype X] [DecidableEq X]
    {p q : PP X} {E : Matrix q.portLayout.port p.portLayout.port ℂ} {a : ℝ}
    (hc : ValuedColumnCost b.t p.portLayout q.portLayout E a) (h : p.Action q 1 E) :
    p.totalₚ b ≤ q.totalₚ b + (p.size + q.size) *
      (100 * (p.portLayout.rad + q.portLayout.rad + b.t + a))

open OAI.Analysis Filter

variable {W : ValuedEnvironment ι} {d : Bulk ι} {X Y Z : Frame ι}

/-- Trimmed total volume (scaled by d). -/
def ValuedPresentation.vol (p : ValuedPresentation W d X) : RealGerm W.U :=
  trim W.U (fun i => (p.pp i).totalₚ (W.bell i) / d i)

/-- Adjoining M(p) to q costs nothing at scale d. -/
def ValuedPresentation.Arrow (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) (M : Mats Y X) : Prop :=
  (p.merge q M).vol = q.vol

/-- Laws of volume needed for localization. -/
structure ValuedLatticeLawsAt (W : ValuedEnvironment ι) (d : Bulk ι) : Prop where
  sum {X Y : Frame ι} (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) :
    (p.sum q).vol = p.vol + q.vol
  mono {X : Frame ι} {p q : ValuedPresentation W d X} :
    p.Lit q 1 → p.vol ≤ q.vol
  defect {X Y : Frame ι} (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) (M : Mats Y X) :
    (p.merge q M).vol + (p.guardAlong q M).vol = p.vol + q.vol

/-- Assembly interface: literal calculus and volume laws. -/
class ValuedLatticeLaws : Prop extends ValuedArrowLaws, ValuedVolumeLaws where
  valid {ι : Type} {W : ValuedEnvironment ι} {d : Bulk ι} : ValuedLatticeLawsAt W d

namespace ValuedPresentation

variable [ValuedLatticeLaws] {p p' : ValuedPresentation W d X} {q q' : ValuedPresentation W d Y}
  {r : ValuedPresentation W d Z} {M : Mats Y X} {N : Mats Z Y}

lemma Lit.vol_le (h : p.Lit p' 1) : p.vol ≤ p'.vol :=
  ValuedLatticeLaws.valid.mono h

lemma arrow_guard_iff : p.Arrow q M ↔ (p.guardAlong q M).vol = p.vol := by
  unfold Arrow
  constructor <;> intro h <;> linarith only [h, ValuedLatticeLaws.valid.defect p q M]

lemma Arrow.extend (h : p.Arrow q M) :
    ∃ r, p.Lit r M ∧ q.Lit r 1 ∧ r.vol = q.vol :=
  ⟨_, lit_merge_left .., lit_merge_right .., h⟩

lemma Arrow.shrink (h : p.Arrow q M) :
    ∃ s : ValuedPresentation W d X, s.Lit p 1 ∧ s.Lit q M ∧ s.vol = p.vol :=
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

lemma arrow_one (p : ValuedPresentation W d X) : p.Arrow p 1 :=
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

omit [ValuedLatticeLaws] in
lemma Arrow.rescale {e : Bulk ι} (h : p.Arrow q M) (s : W.Fits d e) :
    (p.rescale s).Arrow (q.rescale s) M :=
  s.trim_rescale (f := fun i => ((p.merge q M).pp i).totalₚ (W.bell i))
    (g := fun i => (q.pp i).totalₚ (W.bell i)) h

end ValuedPresentation

/-! ## Localization -/

/-- Presented lattices, i.e. representatives modulo zero gap both ways. -/
def ValuedLattice (W : ValuedEnvironment ι) (d : Bulk ι) (X : Frame ι) :=
  Quot (fun p q : ValuedPresentation W d X => p.Arrow q 1 ∧ q.Arrow p 1)

/-- The lattice presented by a representative. -/
def ValuedPresentation.lat (p : ValuedPresentation W d X) : ValuedLattice W d X := Quot.mk _ p

namespace ValuedLattice

lemma exists_rep (x : ValuedLattice W d X) : ∃ p : ValuedPresentation W d X, p.lat = x :=
  Quot.exists_rep x

/-- A representative, chosen arbitrarily. -/
def rep (x : ValuedLattice W d X) : ValuedPresentation W d X := x.exists_rep.choose

@[simp] lemma rep_lat (x : ValuedLattice W d X) : x.rep.lat = x :=
  x.exists_rep.choose_spec

/-- The arrow relation. -/
def Arrow (x : ValuedLattice W d X) (y : ValuedLattice W d Y) (M : Mats Y X) : Prop :=
  x.rep.Arrow y.rep M

instance : LE (ValuedLattice W d X) := ⟨fun x y => x.Arrow y 1⟩

@[simp] lemma arrow_one_iff (x y : ValuedLattice W d X) : x.Arrow y 1 ↔ x ≤ y := Iff.rfl

/-- Direct sum. -/
def sum (x : ValuedLattice W d X) (y : ValuedLattice W d Y) : ValuedLattice W d (X.sum Y) :=
  (x.rep.sum y.rep).lat

/-- Pushforward along a surjection. -/
def push (x : ValuedLattice W d X) (Y : Frame ι) (M : Mats Y X) (h : ∀ i, Surj (M i)) : ValuedLattice W d Y :=
  (x.rep.push Y M h).lat

/-- Pullback along an injection. -/
def pull (y : ValuedLattice W d Y) (X : Frame ι) (M : Mats Y X) (h : ∀ i, Inj (M i)) : ValuedLattice W d X :=
  (y.rep.pull X M h).lat

def rescale {e : Bulk ι} (x : ValuedLattice W d X) (s : W.Fits d e) : ValuedLattice W e X :=
  (x.rep.rescale s).lat

/-- Adjoin the image of x to y. -/
def merge (x : ValuedLattice W d X) (y : ValuedLattice W d Y) (M : Mats Y X) : ValuedLattice W d Y :=
  (x.sum y).push Y _ (fun i => Surj.codiag (M i))

/-- Restrict x to those mapping to y. -/
def guardAlong (x : ValuedLattice W d X) (y : ValuedLattice W d Y) (M : Mats Y X) : ValuedLattice W d X :=
  (x.sum y).pull X _ (fun i => Inj.graph (M i))

end ValuedLattice

variable [ValuedLatticeLaws]
  {M M' : Mats Y X} {N : Mats Z Y} {T : Mats Z X}
  {p p' : ValuedPresentation W d X} {q : ValuedPresentation W d Y} {r : ValuedPresentation W d Z}
  {x x' : ValuedLattice W d X} {y y' : ValuedLattice W d Y} {z : ValuedLattice W d Z}

namespace ValuedPresentation

lemma lat_eq : p.lat = p'.lat ↔ p.Arrow p' 1 ∧ p'.Arrow p 1 := by
  let s : Setoid (ValuedPresentation W d X) :=
    ⟨fun a b => a.Arrow b 1 ∧ b.Arrow a 1, fun a => ⟨a.arrow_one,a.arrow_one⟩,
      And.symm, fun i j => ⟨i.1.post j.1,j.2.post i.2⟩⟩
  exact ⟨Quotient.exact (s := s) (a := p) (b := p'), Quotient.sound (s := s)⟩

lemma lat_arrow : p.lat.Arrow q.lat M ↔ p.Arrow q M := by
  obtain ⟨a,b⟩ := lat_eq.mp p.lat.rep_lat
  obtain ⟨c,d⟩ := lat_eq.mp q.lat.rep_lat
  unfold ValuedLattice.Arrow
  exact ⟨fun h => (h.pre b).post c, fun h => (h.pre a).post d⟩

lemma lat_le : p.lat ≤ p'.lat ↔ p.Arrow p' 1 := lat_arrow

lemma Lit.lat_arrow (h : p.Lit q M) : p.lat.Arrow q.lat M := ValuedPresentation.lat_arrow.mpr h.arrow

lemma Lit.lat_le (h : p.Lit p' 1) : p.lat ≤ p'.lat := h.lat_arrow

end ValuedPresentation

namespace ValuedLattice

instance : PartialOrder (ValuedLattice W d X) where
  le_refl x := x.rep.arrow_one
  le_trans _ _ _ := ValuedPresentation.Arrow.post
  le_antisymm x y h k := by
    simpa using (ValuedPresentation.lat_eq (p := x.rep) (p' := y.rep)).mpr ⟨h,k⟩

lemma Arrow.pre (h : x.Arrow y M) (i : x' ≤ x) : x'.Arrow y M :=
  ValuedPresentation.Arrow.pre h i

lemma Arrow.post (h : x.Arrow y M) (j : y ≤ y') : x.Arrow y' M :=
  ValuedPresentation.Arrow.post h j

lemma arrow_one (x : ValuedLattice W d X) : x.Arrow x 1 := x.rep.arrow_one
lemma arrow_zero (x : ValuedLattice W d X) (y : ValuedLattice W d Y) : x.Arrow y 0 :=
  (x.rep.lit_zero y.rep).arrow

lemma Arrow.comp (h : y.Arrow z N) (k : x.Arrow y M) :
    x.Arrow z (fun i => N i * M i) := ValuedPresentation.Arrow.comp h k

lemma push_arrow {hm : ∀ i, Surj (M i)} :
    (x.push Y M hm).Arrow z N ↔ x.Arrow z (fun i => N i * M i) := by
  nth_rw 1 [← z.rep_lat]
  rw [push, ValuedPresentation.lat_arrow, ValuedPresentation.push_arrow]
  rfl

lemma arrow_pull {hn : ∀ i, Inj (N i)} :
    x.Arrow (z.pull Y N hn) M ↔ x.Arrow z (fun i => N i * M i) := by
  nth_rw 1 [← x.rep_lat]
  rw [pull, ValuedPresentation.lat_arrow, ValuedPresentation.arrow_pull]
  rfl

lemma arrow_rows :
    x.Arrow (y.sum z) (fun i => fromRows (M i) (T i)) ↔ x.Arrow y M ∧ x.Arrow z T := by
  nth_rw 1 [← x.rep_lat]
  rw [sum, ValuedPresentation.lat_arrow, ValuedPresentation.arrow_rows]
  rfl

lemma arrow_cols :
    (x.sum y).Arrow z (fun i => fromCols (T i) (N i)) ↔ x.Arrow z T ∧ y.Arrow z N := by
  nth_rw 1 [← z.rep_lat]
  rw [sum, ValuedPresentation.lat_arrow, ValuedPresentation.arrow_cols]
  rfl

lemma push_le {hm : ∀ i, Surj (M i)} : x.push Y M hm ≤ y ↔ x.Arrow y M := by
  rw [← arrow_one_iff, push_arrow]
  simp

lemma le_pull {hm : ∀ i, Inj (M i)} : x ≤ y.pull X M hm ↔ x.Arrow y M := by
  rw [← arrow_one_iff, arrow_pull]
  simp

lemma arrow_push (x : ValuedLattice W d X) (Y : Frame ι) (M : Mats Y X) (hm : ∀ i, Surj (M i)) :
    x.Arrow (x.push Y M hm) M := (push_le (hm := hm)).mp le_rfl

lemma pull_arrow (y : ValuedLattice W d Y) (X : Frame ι) (M : Mats Y X) (hm : ∀ i, Inj (M i)) :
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
  obtain ⟨_,h,k,v⟩ := ValuedPresentation.Arrow.extend h
  exact ValuedPresentation.Arrow.of_extend (h.congr e) k v.le

lemma sum_le {z : ValuedLattice W d (X.sum Y)} :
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

instance : Lattice (ValuedLattice W d X) where
  sup x y := x.merge y 1
  inf x y := x.guardAlong y 1
  le_sup_left x y := ((merge_le (M := 1) (x := x) (y := y)).mp le_rfl).1
  le_sup_right x y := ((merge_le (M := 1) (x := x) (y := y)).mp le_rfl).2
  sup_le _ _ _ h k := merge_le.mpr ⟨h,k⟩
  inf_le_left x y := ((le_guardAlong (M := 1) (x := x) (y := y)).mp le_rfl).1
  inf_le_right x y := ((le_guardAlong (M := 1) (x := x) (y := y)).mp le_rfl).2
  le_inf _ _ _ h k := le_guardAlong.mpr ⟨h,k⟩

lemma merge_one (x x' : ValuedLattice W d X) : x.merge x' 1 = x ⊔ x' := rfl
lemma guardAlong_one (x x' : ValuedLattice W d X) : x.guardAlong x' 1 = x ⊓ x' := rfl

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

lemma push_one (x : ValuedLattice W d X) :
    x.push X 1 (fun _ => Surj.one) = x :=
  eq_of_forall_ge_iff fun _ => push_le

lemma push_push (x : ValuedLattice W d X) (Y Z : Frame ι) (M : Mats Y X) (N : Mats Z Y)
    (hm : ∀ i, Surj (M i)) (hn : ∀ i, Surj (N i)) :
    (x.push Y M hm).push Z N hn =
      x.push Z _ (fun i => (hn i).mul (hm i)) :=
  eq_of_forall_ge_iff fun _ => by rw [push_le, push_arrow, push_le]

lemma push_congr {hm : ∀ i, Surj (M i)} {hm' : ∀ i, Surj (M' i)}
    (x : ValuedLattice W d X) (e : ∀ᶠ i in W.U, M i = M' i) :
    x.push Y M hm = x.push Y M' hm' :=
  eq_of_forall_ge_iff fun _ => by
    rw [push_le, push_le]
    exact ⟨fun h => h.congr e, fun h => h.congr (e.mono fun _ => Eq.symm)⟩

end ValuedLattice

namespace ValuedPresentation

lemma push_lat (p : ValuedPresentation W d X) (Y : Frame ι) (M : Mats Y X) (hm : ∀ i, Surj (M i)) :
    (p.push Y M hm).lat = p.lat.push Y M hm := by
  apply eq_of_forall_ge_iff
  rintro y
  obtain ⟨q,rfl⟩ := y.exists_rep
  rw [lat_le, push_arrow, ValuedLattice.push_le, lat_arrow]
  simp

lemma pull_lat (q : ValuedPresentation W d Y) (X : Frame ι) (M : Mats Y X) (hm : ∀ i, Inj (M i)) :
    (q.pull X M hm).lat = q.lat.pull X M hm := by
  apply eq_of_forall_le_iff
  rintro x
  obtain ⟨p,rfl⟩ := x.exists_rep
  rw [lat_le, arrow_pull, ValuedLattice.le_pull, lat_arrow]
  simp

lemma sum_lat (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) :
    (p.sum q).lat = p.lat.sum q.lat := by
  apply eq_of_forall_ge_iff
  rintro z
  obtain ⟨r,rfl⟩ := z.exists_rep
  rw [ValuedLattice.sum_le, lat_arrow, lat_arrow, ← arrow_cols]
  simp only [fromCols_fromRows_eq_fromBlocks, fromBlocks_one, lat_le]
  rfl

lemma merge_lat (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) (M : Mats Y X) :
    (p.merge q M).lat = p.lat.merge q.lat M := by
  rw [merge, push_lat, sum_lat]
  rfl

lemma guardAlong_lat (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) (M : Mats Y X) :
    (p.guardAlong q M).lat = p.lat.guardAlong q.lat M := by
  rw [guardAlong, pull_lat, sum_lat]
  rfl

lemma rescale_lat {e : Bulk ι} (p : ValuedPresentation W d X) (s : W.Fits d e) :
    (p.rescale s).lat = p.lat.rescale s := by
  obtain ⟨h,k⟩ := lat_eq.mp p.lat.rep_lat.symm
  exact lat_eq.mpr ⟨h.rescale s,k.rescale s⟩

lemma vol_lat_rep (p : ValuedPresentation W d X) : p.lat.rep.vol = p.vol := by
  obtain ⟨h,k⟩ := lat_eq.mp p.lat.rep_lat
  exact le_antisymm h.vol_le k.vol_le

lemma vol_shift (p : ValuedPresentation W d X) (s : ℝ) :
    (p.shift s).vol = p.vol + trim W.U (fun i => (s * X.dim i) / d i) := by
  rw [vol, vol, ← trim_add]
  congr 1
  ext i
  rw [shift_pp]
  exact (congrArg (· / d i) (ValuedVolumeLaws.shift (W.bell i) (p.pp i) s)).trans (add_div ..)

end ValuedPresentation

namespace ValuedLattice

omit [ValuedLatticeLaws] in
def translate (x : ValuedLattice W d X) (s : ℝ) : ValuedLattice W d X :=
  x.push X _ (fun i => Surj.dilationₚ (W.t i) s (X i))

theorem translate_lat (p : ValuedPresentation W d X) (s : ℝ) :
    translate p.lat s = (p.shift s).lat :=
  (p.push_lat ..).symm

lemma translate_vol (x : ValuedLattice W d X) (s : ℝ) :
    (translate x s).rep.vol = x.rep.vol + trim W.U (fun i => (s * X.dim i) / d i) := by
  obtain ⟨p,rfl⟩ := x.exists_rep
  rw [translate_lat, ValuedPresentation.vol_lat_rep, ValuedPresentation.vol_lat_rep, ValuedPresentation.vol_shift]

lemma defect_aux (x : ValuedLattice W d X) (y : ValuedLattice W d Y) (M : Mats Y X) :
    (x.merge y M).rep.vol + (x.guardAlong y M).rep.vol = x.rep.vol + y.rep.vol := by
  obtain ⟨p,rfl⟩ := x.exists_rep
  obtain ⟨q,rfl⟩ := y.exists_rep
  simp only [← ValuedPresentation.merge_lat, ← ValuedPresentation.guardAlong_lat, ValuedPresentation.vol_lat_rep]
  exact ValuedLatticeLaws.valid.defect ..

instance : ShiftedLattice.Ledger (ValuedLattice W d X) (RealGerm W.U) where
  vol x := x.rep.vol
  vol_strictMono := fun _ _ h =>
    lt_of_not_ge fun k => h.not_ge (ValuedPresentation.Arrow.symm h.le k)
  vol_sup_add_vol_inf x y := defect_aux x y 1
  shift := translate
  shift_zero x := by
    rw [translate]
    exact (push_congr (hm' := fun _ => Surj.one) (M' := 1) x
      (.of_forall fun _ => dilation_zeroₚ ..)).trans (push_one x)
  shift_shift x s t := by
    unfold translate
    rw [push_push]
    exact push_congr x (.of_forall fun _ => dilation_compₚ ..)
  shift_mono_left _ := fun _ _ h => push_mono h ..
  shift_mono_right x := by
    obtain ⟨p,rfl⟩ := x.exists_rep
    intro s t h
    rw [translate_lat, translate_lat]
    exact (p.lit_shift h).lat_le
  vol_shift_sub x y s := by rw [translate_vol, translate_vol, add_sub_add_right_eq_sub]

open ShiftedLattice

lemma vol_shift (x : ValuedLattice W d X) (s : ℝ) :
    vol (shift x s) = vol x + trim W.U (fun i => (s * X.dim i) / d i) :=
  translate_vol ..

lemma shift_eq (x : ValuedLattice W d X) (s : ℝ) :
    shift x s = x.push X _ (fun i => Surj.dilationₚ (W.t i) s (X i)) :=
  rfl

lemma defect (x : ValuedLattice W d X) (y : ValuedLattice W d Y) (M : Mats Y X) :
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

end ValuedLattice

lemma ValuedPresentation.shift_lat (p : ValuedPresentation W d X) (s : ℝ) :
    (p.shift s).lat = ShiftedLattice.shift p.lat s :=
  (ValuedLattice.translate_lat ..).symm

lemma ValuedPresentation.vol_lat (p : ValuedPresentation W d X) : ShiftedLattice.vol p.lat = p.vol :=
  p.vol_lat_rep

namespace ValuedLattice

open ShiftedLattice

lemma vol_sum (x : ValuedLattice W d X) (y : ValuedLattice W d Y) :
    vol (x.sum y) = vol x + vol y := by
  obtain ⟨p,rfl⟩ := x.exists_rep
  obtain ⟨q,rfl⟩ := y.exists_rep
  simp only [← ValuedPresentation.sum_lat, ValuedPresentation.vol_lat]
  exact ValuedLatticeLaws.valid.sum ..

/-- Determinant rule. -/
lemma vol_gl (x : ValuedLattice W d X) (M : Mats X X) (h : ∀ i, Surj (M i)) :
    vol (x.push X M h) = vol x +
      trim W.U (fun i => (W.t i * Real.log (ν (M i).det)) / d i) := by
  obtain ⟨p,rfl⟩ := x.exists_rep
  rw [← ValuedPresentation.push_lat, ValuedPresentation.vol_lat, ValuedPresentation.vol_lat, ValuedPresentation.vol, ValuedPresentation.vol, ← trim_add]
  simp only [ValuedPresentation.push_pp, ValuedVolumeLaws.gl, add_div]
  rfl

end ValuedLattice

/-- Lattices on a register, at the dimension scale of the register. -/
abbrev ValuedRegisterLattice (W : ValuedEnvironment ι) (R : Reg ι) := ValuedLattice W R.bulk R

/-- Origin, the wire at vertical position zero. -/
def originₚ (W : ValuedEnvironment ι) (R : Reg ι) : ValuedRegisterLattice W R :=
  (ValuedPresentation.origin W R).lat

open ShiftedLattice
variable {R : Reg ι}

lemma ValuedRegisterLattice.vol_shift (x : ValuedRegisterLattice W R) (s : ℝ) :
    vol (shift x s) = vol x + algebraMap ℝ _ s := by
  rw [ValuedLattice.vol_shift]
  simp [mul_div_assoc, div_self (R.dim_pos _).ne']

lemma vol_floor_latₚ (p : ValuedPresentation W R.bulk R) :
    vol p.lat = trim W.U (fun i => (p.pp i).volₚ (W.bell i)) :=
  p.vol_lat

lemma vol_originₚ (W : ValuedEnvironment ι) (R : Reg ι) : vol (originₚ W R) = 0 := by
  rw [originₚ, ValuedPresentation.vol_lat, ValuedPresentation.vol]
  simp [ValuedVolumeLaws.wire]

end OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.Schanuel.Presentation

/-- Assembly node: cloud calculus is sound in all p environments.
With `[ValuedLatticeTheory]` and `[HasFullValueGroup]`, typeclasses supply `ValuedLatticeLaws`. -/
class ValuedLatticeTheory : Prop where
  sound [HasFullValueGroup] : ValuedLatticeLaws

attribute [instance] ValuedLatticeTheory.sound

end OAI.NumberTheory.Transcendence.PadicSchanuel
