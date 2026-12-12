module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.LatticeOperations
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.LatticeOperations

/-!
# Ambient lattice API

Thin joint interface adapting Schanuel.Presentation Lat + Lat/API
and PadicSchanuel.Lattices Lat + Lat/API. Mechanical transforms + hand edits;
grouped by corresponding source module.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.AmbientLattice

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.Analysis
open Filter Matrix

variable {ι : Type} {C : PriceSystem ι} {d e : Bulk ι} {X Y Z : Frame ι}
variable {x x' : AmbientLattice C d X} {y y' : AmbientLattice C d Y} {z : AmbientLattice C d Z}
  {M M' : Mats Y X} {N : Mats Z Y}

def reindex (x : AmbientLattice C d X) (Y : Frame ι) (s : ∀ i, X i ≃ Y i) : AmbientLattice C d Y :=
  x.push Y _ (fun i => .pmat (s i))

variable [Hot]

section
/-! ## From Presentation/Lat -/

variable {T : Mats Z X}

@[simp] lemma arrow_one_iff (x y : AmbientLattice C d X) : x.Arrow y 1 ↔ x ≤ y := by
  cases C using PriceSystem.split
  · exact Lat.arrow_one_iff x y
  · exact ValuedLattice.arrow_one_iff x y

lemma Arrow.pre (h : x.Arrow y M) (i : x' ≤ x) : x'.Arrow y M := by
  cases C using PriceSystem.split
  · exact Lat.Arrow.pre h i
  · exact ValuedLattice.Arrow.pre h i

lemma Arrow.post (h : x.Arrow y M) (j : y ≤ y') : x.Arrow y' M := by
  cases C using PriceSystem.split
  · exact Lat.Arrow.post h j
  · exact ValuedLattice.Arrow.post h j

lemma arrow_one (x : AmbientLattice C d X) : x.Arrow x 1 := by
  cases C using PriceSystem.split
  · exact Lat.arrow_one x
  · exact ValuedLattice.arrow_one x

lemma arrow_zero (x : AmbientLattice C d X) (y : AmbientLattice C d Y) : x.Arrow y 0 := by
  cases C using PriceSystem.split
  · exact Lat.arrow_zero x y
  · exact ValuedLattice.arrow_zero x y

lemma Arrow.comp (h : y.Arrow z N) (k : x.Arrow y M) :
    x.Arrow z (fun i => N i * M i) := by
  cases C using PriceSystem.split
  · exact Lat.Arrow.comp h k
  · exact ValuedLattice.Arrow.comp h k

lemma push_arrow {hm : ∀ i, Surj (M i)} :
    (x.push Y M hm).Arrow z N ↔ x.Arrow z (fun i => N i * M i) := by
  cases C using PriceSystem.split
  · exact Lat.push_arrow
  · exact ValuedLattice.push_arrow

lemma arrow_pull {hn : ∀ i, Inj (N i)} :
    x.Arrow (z.pull Y N hn) M ↔ x.Arrow z (fun i => N i * M i) := by
  cases C using PriceSystem.split
  · exact Lat.arrow_pull
  · exact ValuedLattice.arrow_pull

lemma arrow_rows :
    x.Arrow (y.sum z) (fun i => fromRows (M i) (T i)) ↔ x.Arrow y M ∧ x.Arrow z T := by
  cases C using PriceSystem.split
  · exact Lat.arrow_rows
  · exact ValuedLattice.arrow_rows

lemma arrow_cols :
    (x.sum y).Arrow z (fun i => fromCols (T i) (N i)) ↔ x.Arrow z T ∧ y.Arrow z N := by
  cases C using PriceSystem.split
  · exact Lat.arrow_cols
  · exact ValuedLattice.arrow_cols

lemma push_le {hm : ∀ i, Surj (M i)} : x.push Y M hm ≤ y ↔ x.Arrow y M := by
  cases C using PriceSystem.split
  · exact Lat.push_le
  · exact ValuedLattice.push_le

lemma le_pull {hm : ∀ i, Inj (M i)} : x ≤ y.pull X M hm ↔ x.Arrow y M := by
  cases C using PriceSystem.split
  · exact Lat.le_pull
  · exact ValuedLattice.le_pull

lemma arrow_push (x : AmbientLattice C d X) (Y : Frame ι) (M : Mats Y X) (hm : ∀ i, Surj (M i)) :
    x.Arrow (x.push Y M hm) M := by
  cases C using PriceSystem.split
  · exact Lat.arrow_push x Y M hm
  · exact ValuedLattice.arrow_push x Y M hm

lemma pull_arrow (y : AmbientLattice C d Y) (X : Frame ι) (M : Mats Y X) (hm : ∀ i, Inj (M i)) :
    (y.pull X M hm).Arrow y M := by
  cases C using PriceSystem.split
  · exact Lat.pull_arrow y X M hm
  · exact ValuedLattice.pull_arrow y X M hm

lemma Arrow.rows (h : x.Arrow y M) (k : x.Arrow z T) :
    x.Arrow (y.sum z) (fun i => fromRows (M i) (T i)) := by
  cases C using PriceSystem.split
  · exact Lat.Arrow.rows h k
  · exact ValuedLattice.Arrow.rows h k

lemma Arrow.cols (h : x.Arrow z T) (k : y.Arrow z N) :
    (x.sum y).Arrow z (fun i => fromCols (T i) (N i)) := by
  cases C using PriceSystem.split
  · exact Lat.Arrow.cols h k
  · exact ValuedLattice.Arrow.cols h k

lemma Arrow.add (h : x.Arrow y M) (k : x.Arrow y M') : x.Arrow y (M + M') := by
  cases C using PriceSystem.split
  · exact Lat.Arrow.add h k
  · exact ValuedLattice.Arrow.add h k

lemma Arrow.neg (h : x.Arrow y M) : x.Arrow y (-M) := by
  cases C using PriceSystem.split
  · exact Lat.Arrow.neg h
  · exact ValuedLattice.Arrow.neg h

lemma Arrow.congr (h : x.Arrow y M) (e : ∀ᶠ i in C.U, M i = M' i) : x.Arrow y M' := by
  cases C using PriceSystem.split
  · exact Lat.Arrow.congr h e
  · exact ValuedLattice.Arrow.congr h e

lemma sum_le {z : AmbientLattice C d (X.sum Y)} :
    x.sum y ≤ z ↔ x.Arrow z (fun _ => fromRows 1 0) ∧ y.Arrow z (fun _ => fromRows 0 1) := by
  cases C using PriceSystem.split
  · exact Lat.sum_le
  · exact ValuedLattice.sum_le

lemma merge_arrow :
    (x.merge y M).Arrow z N ↔ x.Arrow z (fun i => N i * M i) ∧ y.Arrow z N := by
  cases C using PriceSystem.split
  · exact Lat.merge_arrow
  · exact ValuedLattice.merge_arrow

lemma arrow_guardAlong :
    x.Arrow (y.guardAlong z N) M ↔ x.Arrow y M ∧ x.Arrow z (fun i => N i * M i) := by
  cases C using PriceSystem.split
  · exact Lat.arrow_guardAlong
  · exact ValuedLattice.arrow_guardAlong

lemma merge_le : x.merge y M ≤ y' ↔ x.Arrow y' M ∧ y ≤ y' := by
  cases C using PriceSystem.split
  · exact Lat.merge_le
  · exact ValuedLattice.merge_le

lemma le_guardAlong : x' ≤ x.guardAlong y M ↔ x' ≤ x ∧ x'.Arrow y M := by
  cases C using PriceSystem.split
  · exact Lat.le_guardAlong
  · exact ValuedLattice.le_guardAlong

lemma merge_one (x x' : AmbientLattice C d X) : x.merge x' 1 = x ⊔ x' := by
  cases C using PriceSystem.split
  · exact Lat.merge_one x x'
  · exact ValuedLattice.merge_one x x'

lemma guardAlong_one (x x' : AmbientLattice C d X) : x.guardAlong x' 1 = x ⊓ x' := by
  cases C using PriceSystem.split
  · exact Lat.guardAlong_one x x'
  · exact ValuedLattice.guardAlong_one x x'

lemma sup_arrow : (x ⊔ x').Arrow y M ↔ x.Arrow y M ∧ x'.Arrow y M := by
  cases C using PriceSystem.split
  · exact Lat.sup_arrow
  · exact ValuedLattice.sup_arrow

lemma arrow_inf : x.Arrow (y ⊓ y') M ↔ x.Arrow y M ∧ x.Arrow y' M := by
  cases C using PriceSystem.split
  · exact Lat.arrow_inf
  · exact ValuedLattice.arrow_inf

lemma push_mono (h : x ≤ x') (Y : Frame ι) (M : Mats Y X) (hm : ∀ i, Surj (M i)) :
    x.push Y M hm ≤ x'.push Y M hm := by
  cases C using PriceSystem.split
  · exact Lat.push_mono h Y M hm
  · exact ValuedLattice.push_mono h Y M hm

lemma pull_mono (h : y ≤ y') (X : Frame ι) (M : Mats Y X) (hm : ∀ i, Inj (M i)) :
    y.pull X M hm ≤ y'.pull X M hm := by
  cases C using PriceSystem.split
  · exact Lat.pull_mono h X M hm
  · exact ValuedLattice.pull_mono h X M hm

lemma push_one (x : AmbientLattice C d X) :
    x.push X 1 (fun _ => Surj.one) = x := by
  cases C using PriceSystem.split
  · exact Lat.push_one x
  · exact ValuedLattice.push_one x

lemma push_push (x : AmbientLattice C d X) (Y Z : Frame ι) (M : Mats Y X) (N : Mats Z Y)
    (hm : ∀ i, Surj (M i)) (hn : ∀ i, Surj (N i)) :
    (x.push Y M hm).push Z N hn =
      x.push Z _ (fun i => (hn i).mul (hm i)) := by
  cases C using PriceSystem.split
  · exact Lat.push_push x Y Z M N hm hn
  · exact ValuedLattice.push_push x Y Z M N hm hn

lemma push_congr {hm : ∀ i, Surj (M i)} {hm' : ∀ i, Surj (M' i)}
    (x : AmbientLattice C d X) (e : ∀ᶠ i in C.U, M i = M' i) :
    x.push Y M hm = x.push Y M' hm' := by
  cases C using PriceSystem.split
  · exact Lat.push_congr x e
  · exact ValuedLattice.push_congr x e

lemma vol_shift (x : AmbientLattice C d X) (s : ℝ) :
    vol (shift x s) = vol x + trim C.ultra (fun i => (s * X.dim i) / d i) := by
  cases C using PriceSystem.split
  · exact Lat.vol_shift x s
  · exact ValuedLattice.vol_shift x s

lemma defect (x : AmbientLattice C d X) (y : AmbientLattice C d Y) (M : Mats Y X) :
    vol (x.merge y M) + vol (x.guardAlong y M) = vol x + vol y := by
  cases C using PriceSystem.split
  · exact Lat.defect x y M
  · exact ValuedLattice.defect x y M

lemma arrow_iff_merge_vol :
    x.Arrow y M ↔ vol (x.merge y M) = vol y := by
  cases C using PriceSystem.split
  · exact Lat.arrow_iff_merge_vol
  · exact ValuedLattice.arrow_iff_merge_vol

lemma vol_sum (x : AmbientLattice C d X) (y : AmbientLattice C d Y) :
    vol (x.sum y) = vol x + vol y := by
  cases C using PriceSystem.split
  · exact Lat.vol_sum x y
  · exact ValuedLattice.vol_sum x y

lemma vol_gl (x : AmbientLattice C d X) (M : Mats X X) (h : ∀ i, Surj (M i)) :
    vol (x.push X M h) = vol x +
      trim C.ultra (fun i => (C.t i * Real.log (C.v (M i).det)) / d i) := by
  cases C using PriceSystem.split
  · exact Lat.vol_gl x M h
  · exact ValuedLattice.vol_gl x M h

end

/-! ## From Presentation/Lat/API -/

variable {T : Frame ι}

lemma pull_one (x : AmbientLattice C d X) :
    x.pull X 1 (fun _ => Inj.one) = x := by
  cases C using PriceSystem.split
  · exact Lat.pull_one x
  · exact ValuedLattice.pull_one x

lemma pull_pull (z : AmbientLattice C d Z) (Y X : Frame ι) (N : Mats Z Y) (M : Mats Y X)
    (hn : ∀ i, Inj (N i)) (hm : ∀ i, Inj (M i)) :
    (z.pull Y N hn).pull X M hm =
      z.pull X _ (fun i => (hn i).mul (hm i)) := by
  cases C using PriceSystem.split
  · exact Lat.pull_pull z Y X N M hn hm
  · exact ValuedLattice.pull_pull z Y X N M hn hm

lemma pull_congr {hm : ∀ i, Inj (M i)} {M' : Mats Y X} {hm' : ∀ i, Inj (M' i)}
    (y : AmbientLattice C d Y) (e : ∀ᶠ i in C.U, M i = M' i) :
    y.pull X M hm = y.pull X M' hm' := by
  cases C using PriceSystem.split
  · exact Lat.pull_congr y e
  · exact ValuedLattice.pull_congr y e

lemma push_sup (x x' : AmbientLattice C d X) (Y : Frame ι) (M : Mats Y X)
    (h : ∀ i, Surj (M i)) :
    (x ⊔ x').push Y M h = x.push Y M h ⊔ x'.push Y M h := by
  cases C using PriceSystem.split
  · exact Lat.push_sup x x' Y M h
  · exact ValuedLattice.push_sup x x' Y M h

lemma pull_inf (y y' : AmbientLattice C d Y) (X : Frame ι) (M : Mats Y X)
    (h : ∀ i, Inj (M i)) :
    (y ⊓ y').pull X M h = y.pull X M h ⊓ y'.pull X M h := by
  cases C using PriceSystem.split
  · exact Lat.pull_inf y y' X M h
  · exact ValuedLattice.pull_inf y y' X M h

lemma merge_eq_sup (x : AmbientLattice C d X) (y : AmbientLattice C d Y) (M : Mats Y X)
    (h : ∀ i, Surj (M i)) :
    x.merge y M = x.push Y M h ⊔ y := by
  cases C using PriceSystem.split
  · exact Lat.merge_eq_sup x y M h
  · exact ValuedLattice.merge_eq_sup x y M h

lemma guardAlong_eq_inf (x : AmbientLattice C d X) (y : AmbientLattice C d Y) (M : Mats Y X)
    (h : ∀ i, Inj (M i)) :
    x.guardAlong y M = x ⊓ y.pull X M h := by
  cases C using PriceSystem.split
  · exact Lat.guardAlong_eq_inf x y M h
  · exact ValuedLattice.guardAlong_eq_inf x y M h

lemma merge_pull (x : AmbientLattice C d X) (Y : Frame ι) (M : Mats Y X) (N : Mats X Y)
    (h : ∀ i, Surj (M i)) (k : ∀ i, Inj (N i)) (hmn : ∀ i, M i * N i = 1) :
    x.merge (x.pull Y N k) M = x.push Y M h := by
  cases C using PriceSystem.split
  · exact Lat.merge_pull x Y M N h k hmn
  · exact ValuedLattice.merge_pull x Y M N h k hmn

lemma le_sum {z : AmbientLattice C d (X.sum Y)} :
    z ≤ x.sum y ↔ z.Arrow x (fun _ => fromCols 1 0) ∧ z.Arrow y (fun _ => fromCols 0 1) := by
  cases C using PriceSystem.split
  · exact Lat.le_sum
  · exact ValuedLattice.le_sum

lemma sum_mono (h : x ≤ x') (k : y ≤ y') : x.sum y ≤ x'.sum y' := by
  cases C using PriceSystem.split
  · exact Lat.sum_mono h k
  · exact ValuedLattice.sum_mono h k

lemma sup_sum (x x' : AmbientLattice C d X) (y y' : AmbientLattice C d Y) :
    x.sum y ⊔ x'.sum y' = (x ⊔ x').sum (y ⊔ y') := by
  cases C using PriceSystem.split
  · exact Lat.sup_sum x x' y y'
  · exact ValuedLattice.sup_sum x x' y y'

lemma inf_sum (x x' : AmbientLattice C d X) (y y' : AmbientLattice C d Y) :
    x.sum y ⊓ x'.sum y' = (x ⊓ x').sum (y ⊓ y') := by
  cases C using PriceSystem.split
  · exact Lat.inf_sum x x' y y'
  · exact ValuedLattice.inf_sum x x' y y'

lemma blocks_arrow {z : AmbientLattice C d Z} {t : AmbientLattice C d T} {N : Mats T Z} :
    (x.sum z).Arrow (y.sum t) (fun i => fromBlocks (M i) 0 0 (N i)) ↔
      x.Arrow y M ∧ z.Arrow t N := by
  cases C using PriceSystem.split
  · exact Lat.blocks_arrow
  · exact ValuedLattice.blocks_arrow

lemma Arrow.shift (h : x.Arrow y M) (s : ℝ) :
    (ShiftedLattice.shift x s).Arrow (ShiftedLattice.shift y s) M := by
  cases C using PriceSystem.split
  · exact Lat.Arrow.shift h s
  · exact ValuedLattice.Arrow.shift h s

lemma shift_arrow {s : ℝ} : (shift x s).Arrow y M ↔ x.Arrow (shift y (-s)) M := by
  cases C using PriceSystem.split
  · exact Lat.shift_arrow
  · exact ValuedLattice.shift_arrow

lemma arrow_shift {s : ℝ} : x.Arrow (shift y s) M ↔ (shift x (-s)).Arrow y M := by
  cases C using PriceSystem.split
  · exact Lat.arrow_shift
  · exact ValuedLattice.arrow_shift

lemma push_shift (x : AmbientLattice C d X) (Y : Frame ι) (M : Mats Y X)
    (h : ∀ i, Surj (M i)) (s : ℝ) :
    (shift x s).push Y M h = shift (x.push Y M h) s := by
  cases C using PriceSystem.split
  · exact Lat.push_shift x Y M h s
  · exact ValuedLattice.push_shift x Y M h s

lemma pull_shift (y : AmbientLattice C d Y) (X : Frame ι) (M : Mats Y X)
    (h : ∀ i, Inj (M i)) (s : ℝ) :
    (shift y s).pull X M h = shift (y.pull X M h) s := by
  cases C using PriceSystem.split
  · exact Lat.pull_shift y X M h s
  · exact ValuedLattice.pull_shift y X M h s

lemma shift_sum (x : AmbientLattice C d X) (y : AmbientLattice C d Y) (s : ℝ) :
    shift (x.sum y) s = (shift x s).sum (shift y s) := by
  cases C using PriceSystem.split
  · exact Lat.shift_sum x y s
  · exact ValuedLattice.shift_sum x y s

lemma gap_sum (x x' : AmbientLattice C d X) (y y' : AmbientLattice C d Y) :
    gap (x.sum y) (x'.sum y') = gap x x' + gap y y' := by
  cases C using PriceSystem.split
  · exact Lat.gap_sum x x' y y'
  · exact ValuedLattice.gap_sum x x' y y'

lemma call_sum (x x' : AmbientLattice C d X) (y y' : AmbientLattice C d Y) (s : ℝ) :
    call (x.sum y) (x'.sum y') s = call x x' s + call y y' s := by
  cases C using PriceSystem.split
  · exact Lat.call_sum x x' y y' s
  · exact ValuedLattice.call_sum x x' y y' s

lemma gap_push (x x' : AmbientLattice C d X) (Y : Frame ι) (M : Mats Y X)
    (h : ∀ i, Surj (M i)) :
    gap (x.push Y M h) (x'.push Y M h) ≤ gap x x' := by
  cases C using PriceSystem.split
  · exact Lat.gap_push x x' Y M h
  · exact ValuedLattice.gap_push x x' Y M h

lemma gap_pull (y y' : AmbientLattice C d Y) (X : Frame ι) (M : Mats Y X)
    (h : ∀ i, Inj (M i)) :
    gap (y.pull X M h) (y'.pull X M h) ≤ gap y y' := by
  cases C using PriceSystem.split
  · exact Lat.gap_pull y y' X M h
  · exact ValuedLattice.gap_pull y y' X M h

lemma call_push (x x' : AmbientLattice C d X) (Y : Frame ι) (M : Mats Y X)
    (h : ∀ i, Surj (M i)) (s : ℝ) :
    call (x.push Y M h) (x'.push Y M h) s ≤ call x x' s := by
  cases C using PriceSystem.split
  · exact Lat.call_push x x' Y M h s
  · exact ValuedLattice.call_push x x' Y M h s

lemma call_pull (y y' : AmbientLattice C d Y) (X : Frame ι) (M : Mats Y X)
    (h : ∀ i, Inj (M i)) (s : ℝ) :
    call (y.pull X M h) (y'.pull X M h) s ≤ call y y' s := by
  cases C using PriceSystem.split
  · exact Lat.call_pull y y' X M h s
  · exact ValuedLattice.call_pull y y' X M h s

lemma Arrow.rescale (h : x.Arrow y M) (p : C.Fits d e) :
    (x.rescale p).Arrow (y.rescale p) M := by
  cases C using PriceSystem.split
  · exact Lat.Arrow.rescale h p
  · exact ValuedLattice.Arrow.rescale h p

lemma rescale_mono (h : x ≤ x') (p : C.Fits d e) :
    x.rescale p ≤ x'.rescale p := by
  cases C using PriceSystem.split
  · exact Lat.rescale_mono h p
  · exact ValuedLattice.rescale_mono h p

omit [Hot] in
@[simp] lemma rescale_self (x : AmbientLattice C d X) (p : C.Fits d d) : x.rescale p = x := by
  cases C using PriceSystem.split
  · exact Lat.rescale_self x p
  · exact ValuedLattice.rescale_self x p

@[simp] lemma rescale_rescale {f : Bulk ι} (x : AmbientLattice C d X)
    (p : C.Fits d e) (q : C.Fits e f) :
    (x.rescale p).rescale q = x.rescale (p.trans q) := by
  cases C using PriceSystem.split
  · exact Lat.rescale_rescale x p q
  · exact ValuedLattice.rescale_rescale x p q

lemma rescale_arrow (p : C.Fits d e) (q : C.Fits e d) :
    (x.rescale p).Arrow (y.rescale p) M ↔ x.Arrow y M := by
  cases C using PriceSystem.split
  · exact Lat.rescale_arrow p q
  · exact ValuedLattice.rescale_arrow p q

lemma rescale_le (p : C.Fits d e) (q : C.Fits e d) :
    x.rescale p ≤ x'.rescale p ↔ x ≤ x' := by
  cases C using PriceSystem.split
  · exact Lat.rescale_le p q
  · exact ValuedLattice.rescale_le p q

lemma rescale_injective (p : C.Fits d e) (q : C.Fits e d) :
    Function.Injective (fun x : AmbientLattice C d X => x.rescale p) := by
  cases C using PriceSystem.split
  · exact Lat.rescale_injective p q
  · exact ValuedLattice.rescale_injective p q

lemma rescale_push (x : AmbientLattice C d X) (p : C.Fits d e) (Y : Frame ι) (M : Mats Y X)
    (h : ∀ i, Surj (M i)) :
    (x.push Y M h).rescale p = (x.rescale p).push Y M h := by
  cases C using PriceSystem.split
  · exact Lat.rescale_push x p Y M h
  · exact ValuedLattice.rescale_push x p Y M h

lemma rescale_pull (y : AmbientLattice C d Y) (p : C.Fits d e) (X : Frame ι) (M : Mats Y X)
    (h : ∀ i, Inj (M i)) :
    (y.pull X M h).rescale p = (y.rescale p).pull X M h := by
  cases C using PriceSystem.split
  · exact Lat.rescale_pull y p X M h
  · exact ValuedLattice.rescale_pull y p X M h

lemma rescale_sum (x : AmbientLattice C d X) (y : AmbientLattice C d Y) (p : C.Fits d e) :
    (x.sum y).rescale p = (x.rescale p).sum (y.rescale p) := by
  cases C using PriceSystem.split
  · exact Lat.rescale_sum x y p
  · exact ValuedLattice.rescale_sum x y p

lemma rescale_merge (x : AmbientLattice C d X) (y : AmbientLattice C d Y) (M : Mats Y X) (p : C.Fits d e) :
    (x.merge y M).rescale p = (x.rescale p).merge (y.rescale p) M := by
  cases C using PriceSystem.split
  · exact Lat.rescale_merge x y M p
  · exact ValuedLattice.rescale_merge x y M p

lemma rescale_guardAlong (x : AmbientLattice C d X) (y : AmbientLattice C d Y) (M : Mats Y X) (p : C.Fits d e) :
    (x.guardAlong y M).rescale p = (x.rescale p).guardAlong (y.rescale p) M := by
  cases C using PriceSystem.split
  · exact Lat.rescale_guardAlong x y M p
  · exact ValuedLattice.rescale_guardAlong x y M p

lemma rescale_sup (x x' : AmbientLattice C d X) (p : C.Fits d e) :
    (x ⊔ x').rescale p = x.rescale p ⊔ x'.rescale p := by
  cases C using PriceSystem.split
  · exact Lat.rescale_sup x x' p
  · exact ValuedLattice.rescale_sup x x' p

lemma rescale_inf (x x' : AmbientLattice C d X) (p : C.Fits d e) :
    (x ⊓ x').rescale p = x.rescale p ⊓ x'.rescale p := by
  cases C using PriceSystem.split
  · exact Lat.rescale_inf x x' p
  · exact ValuedLattice.rescale_inf x x' p

lemma rescale_shift (x : AmbientLattice C d X) (r : ℝ) (p : C.Fits d e) :
    (shift x r).rescale p = shift (x.rescale p) r := by
  cases C using PriceSystem.split
  · exact Lat.rescale_shift x r p
  · exact ValuedLattice.rescale_shift x r p

lemma vol_rescale (p : C.Fits d e) {r : ℝ} (h : vol x = algebraMap ℝ _ r) :
    vol (x.rescale p) = algebraMap ℝ _ (r * C.ratio d e) := by
  cases C using PriceSystem.split
  · exact Lat.vol_rescale p h
  · exact ValuedLattice.vol_rescale p h

lemma vol_sub_rescale {z : AmbientLattice C d Y} (p : C.Fits d e) {r : ℝ}
    (h : vol x - vol z = algebraMap ℝ _ r) :
    vol (x.rescale p) - vol (z.rescale p) = algebraMap ℝ _ (r * C.ratio d e) := by
  cases C using PriceSystem.split
  · exact Lat.vol_sub_rescale p h
  · exact ValuedLattice.vol_sub_rescale p h

lemma gap_rescale (p : C.Fits d e) {r : ℝ} (h : gap x x' = algebraMap ℝ _ r) :
    gap (x.rescale p) (x'.rescale p) = algebraMap ℝ _ (r * C.ratio d e) := by
  cases C using PriceSystem.split
  · exact Lat.gap_rescale p h
  · exact ValuedLattice.gap_rescale p h

lemma call_rescale (p : C.Fits d e) {s r : ℝ} (h : call x x' s = algebraMap ℝ _ r) :
    call (x.rescale p) (x'.rescale p) s = algebraMap ℝ _ (r * C.ratio d e) := by
  cases C using PriceSystem.split
  · exact Lat.call_rescale p h
  · exact ValuedLattice.call_rescale p h

lemma gap_rescale_le (p : C.Fits d e) {r : ℝ} (h : gap x x' ≤ algebraMap ℝ _ r) :
    gap (x.rescale p) (x'.rescale p) ≤ algebraMap ℝ _ (r * C.ratio d e) := by
  cases C using PriceSystem.split
  · exact Lat.gap_rescale_le p h
  · exact ValuedLattice.gap_rescale_le p h

lemma call_rescale_le (p : C.Fits d e) {s r : ℝ} (h : call x x' s ≤ algebraMap ℝ _ r) :
    call (x.rescale p) (x'.rescale p) s ≤ algebraMap ℝ _ (r * C.ratio d e) := by
  cases C using PriceSystem.split
  · exact Lat.call_rescale_le p h
  · exact ValuedLattice.call_rescale_le p h

lemma Arrow.smul (h : x.Arrow y M) {N : Mats Y X} {r : ℝ}
    (hn : ∀ᶠ i in C.U, ∃ c : ℂ, C.v c ≤ Real.exp (r / C.t i) ∧ N i = c • M i) :
    x.Arrow (ShiftedLattice.shift y r) N := by
  cases C using PriceSystem.split
  · exact Lat.Arrow.smul h hn
  · exact ValuedLattice.Arrow.smul h hn

lemma push_eq_of_inverse {N : Mats X Y} {hm : ∀ i, Surj (M i)}
    (hmn : ∀ i, M i * N i = 1) (h : x.Arrow y M) (k : y.Arrow x N) :
    x.push Y M hm = y := by
  cases C using PriceSystem.split
  · exact Lat.push_eq_of_inverse hmn h k
  · exact ValuedLattice.push_eq_of_inverse hmn h k

lemma pull_eq_of_inverse {N : Mats X Y} {hm : ∀ i, Inj (M i)}
    (hnm : ∀ i, N i * M i = 1) (h : x.Arrow y M) (k : y.Arrow x N) :
    y.pull X M hm = x := by
  cases C using PriceSystem.split
  · exact Lat.pull_eq_of_inverse hnm h k
  · exact ValuedLattice.pull_eq_of_inverse hnm h k

lemma vol_reindex (x : AmbientLattice C d X) (Y : Frame ι) (s : ∀ i, X i ≃ Y i) :
    vol (x.reindex Y s) = vol x := by
  cases C using PriceSystem.split
  · exact Lat.vol_reindex x Y s
  · exact ValuedLattice.vol_reindex x Y s

lemma vol_split (z : AmbientLattice C d (X.sum Y)) :
    vol (z.push X _ (fun _ => .fst _ _)) +
      vol (z.pull Y _ (fun _ => .inr _ _)) = vol z := by
  cases C using PriceSystem.split
  · exact Lat.vol_split z
  · exact ValuedLattice.vol_split z

lemma push_eq_pull (x : AmbientLattice C d X) (Y : Frame ι) (M : Mats Y X) (N : Mats X Y)
    (hm : ∀ i, Surj (M i)) (hn : ∀ i, Inj (N i))
    (hmn : ∀ i, M i * N i = 1) (hnm : ∀ i, N i * M i = 1) :
    x.push Y M hm = x.pull Y N hn := by
  cases C using PriceSystem.split
  · exact Lat.push_eq_pull x Y M N hm hn hmn hnm
  · exact ValuedLattice.push_eq_pull x Y M N hm hn hmn hnm

lemma sum_push (x : AmbientLattice C d X) (z : AmbientLattice C d Z) (Y T : Frame ι)
    (M : Mats Y X) (N : Mats T Z)
    (h : ∀ i, Surj (M i)) (k : ∀ i, Surj (N i)) :
    (x.push Y M h).sum (z.push T N k) =
      (x.sum z).push (Y.sum T) _ (fun i => (h i).blocks (k i)) := by
  cases C using PriceSystem.split
  · exact Lat.sum_push x z Y T M N h k
  · exact ValuedLattice.sum_push x z Y T M N h k

lemma sum_pull (y : AmbientLattice C d Y) (t : AmbientLattice C d T) (X Z : Frame ι)
    (M : Mats Y X) (N : Mats T Z)
    (h : ∀ i, Inj (M i)) (k : ∀ i, Inj (N i))
    (h' : ∀ i, Inj (fromBlocks (M i) 0 0 (N i))) :
    (y.pull X M h).sum (t.pull Z N k) = (y.sum t).pull (X.sum Z) _ h' := by
  cases C using PriceSystem.split
  · exact Lat.sum_pull y t X Z M N h k h'
  · exact ValuedLattice.sum_pull y t X Z M N h k h'

end OAI.NumberTheory.Transcendence.PeriodBounds.AmbientLattice
