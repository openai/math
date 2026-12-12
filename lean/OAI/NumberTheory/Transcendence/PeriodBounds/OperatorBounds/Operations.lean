module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.DirectSum
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ClosureMaps
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Admissibility

/-!
# Closure under operations

We give a general principle applying to both places,
both closures, and also register pairs with very different sizes.

Adapted from Schanuel.Presentation.PushPull, Schanuel.Presentation.CellSum and
Schanuel.Winding.Error.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
open Filter Topology

open MeasureTheory in
lemma dist_sq_le_of_call {A B : Type*} [Lattice A] [Lattice B] [Book A] [Book B]
    [MetricSpace A] [MetricSpace B] [Priced A] [Priced B]
    {x x' : A} {y y' : B} {r : ℝ}
    (h : ∀ s : ℝ, 0 ≤ s → call y y' s ≤ call x x' s * r)
    (k : ∀ s : ℝ, 0 ≤ s → call y' y s ≤ call x' x s * r) :
    dist y y' ^ 2 ≤ dist x x' ^ 2 * r := by
  rw [Priced.dist_sq, Priced.dist_sq, mul_assoc, ← integral_mul_const]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine setIntegral_mono_on ((integrable_call ..).add (integrable_call ..))
    (((integrable_call ..).add (integrable_call ..)).mul_const _) measurableSet_Ioi
    (fun s hs => ?_)
  have e := (Set.mem_Ioi.mp hs).le
  exact (add_le_add (h s e) (k s e)).trans_eq (add_mul ..).symm

variable {ι : Type} [Hot] {C : PriceSystem ι}

section
variable {d e e' : Bulk ι} {X Y Z : Frame ι}

/-- One-variable call-nonexpansion with ratio, tested against real bounds. -/
structure Draft (r : ℝ) (f : AmbientLattice C d X → AmbientLattice C e Y) : Prop where
  nonneg : 0 ≤ r
  le {x x' : AmbientLattice C d X} {s a : ℝ} : 0 ≤ s → call x x' s ≤ liftH a →
    call (f x) (f x') s ≤ liftH (a * r)

namespace Draft
variable {f : AmbientLattice C d X → AmbientLattice C e Y} {g : AmbientLattice C e Y → AmbientLattice C e' Z} {r t : ℝ}

lemma seq (h : Draft r f) (k : Draft t g) : Draft (r*t) (fun x => g (f x)) :=
  ⟨mul_nonneg h.nonneg k.nonneg, fun hs i => by rw [← mul_assoc]; exact k.le hs (h.le hs i)⟩

lemma andThen (h : Draft r f) (k : Draft 1 g) : Draft r (fun x => g (f x)) := by
  simpa only [mul_one] using h.seq k

lemma thin (h : Draft r f) {x x'} (hx : Thin x x') : Thin (f x) (f x') :=
  let ⟨_,ha,b⟩ := hx
  ⟨_,ha.mul_const _, fun s hs => h.le hs (b s hs)⟩

lemma same (h : Draft r f) {x x'} (hx : Same x x') : Same (f x) (f x') :=
  ⟨h.thin hx.1,h.thin hx.2⟩

lemma of_le (h : ∀ x x' s, 0 ≤ s → call (f x) (f x') s ≤ call x x' s) :
    Draft 1 f :=
  ⟨zero_le_one, fun hs i => by rw [mul_one]; exact (h _ _ _ hs).trans i⟩

lemma rescale (p : C.Fits d e) :
    Draft (C.ratio d e) (fun x : AmbientLattice C d X => x.rescale p) :=
  ⟨p.ratio_nonneg, fun _ i => AmbientLattice.call_rescale_le p i⟩

lemma push (Y : Frame ι) (M : Mats Y X) (hs) :
    Draft 1 (fun x : AmbientLattice C d X => x.push Y M hs) :=
  of_le fun _ _ _ _ => AmbientLattice.call_push ..

lemma pull (X : Frame ι) (M : Mats Y X) (hs) :
    Draft 1 (fun y : AmbientLattice C d Y => y.pull X M hs) :=
  of_le fun _ _ _ _ => AmbientLattice.call_pull ..

lemma sum_right (y : AmbientLattice C d Y) : Draft 1 (fun x : AmbientLattice C d X => x.sum y) :=
  of_le fun _ _ _ hs => by rw [AmbientLattice.call_sum, call_self_of_nonneg _ hs, add_zero]

lemma sum_left (x : AmbientLattice C d X) : Draft 1 (fun y : AmbientLattice C d Y => x.sum y) :=
  of_le fun _ _ _ hs => by rw [AmbientLattice.call_sum, call_self_of_nonneg _ hs, zero_add]

end Draft
end

variable {X Y Z : Reg ι} {σ : Kind} {r t : ℝ}

namespace Draft
variable {f : Ground C X → Ground C Y}

lemma call_le (h : Draft r f) {x x' : Room C X} {y y' : Room C Y}
    (a : y.val = f x.val) (a' : y'.val = f x'.val) (s : ℝ) (hs : 0 ≤ s) :
    call y y' s ≤ call x x' s * r := by
  rw [← liftH_le (H := OAI.Analysis.RealGerm C.ultra), Component.liftH_call, a, a']
  exact h.le hs (Component.liftH_call ..).ge

lemma lipschitz (h : Draft r f) {g : Room C X → Room C Y}
    (e : ∀ x, (g x).val = f x.val) :
    LipschitzWith ⟨Real.sqrt r, Real.sqrt_nonneg _⟩ g := by
  apply LipschitzWith.of_dist_le_mul
  intro x x'
  change _ ≤ Real.sqrt r * _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt h.nonneg, mul_comm]
  exact dist_sq_le_of_call (h.call_le (e _) (e _)) (h.call_le (e _) (e _))

lemma settled (h : Draft r f)
    (k : ∀ x, AmbientLattice.Valid σ x → AmbientLattice.Valid σ (f x))
    {x} (hx : Settled σ x) (hs : Same (zeroPt C Y) (f x)) :
    Settled σ (f x) := by
  let g (p : Room C X) : Room C Y :=
    ⟨f p.val, hs.trans (h.same (hx.same.symm.trans p.same))⟩
  exact (hx.cured.map g (h.lipschitz (fun _ => rfl)).continuous (fun _ => k _)).settled

lemma settled₂ (f : Ground C X → Ground C Y → Ground C Z)
    (h : ∀ y, Draft r (f · y)) (i : ∀ x, Draft t (f x))
    (k : ∀ x y, AmbientLattice.Valid σ x → AmbientLattice.Valid σ y → AmbientLattice.Valid σ (f x y))
    {x y} (hx : Settled σ x) (hy : Settled σ y)
    (hs : Same (zeroPt C Z) (f x y)) : Settled σ (f x y) := by
  let g (p : Room C X) (q : Room C Y) : Room C Z :=
    ⟨f p.val q.val, (hs.trans ((h _).same (hx.same.symm.trans p.same))).trans
      ((i _).same (hy.same.symm.trans q.same))⟩
  exact (hx.cured.map₂ hy.cured g (LipschitzWith.uncurry
    (fun q => (h q.val).lipschitz (fun _ => rfl))
    (fun p => (i p.val).lipschitz (fun _ => rfl))).continuous (fun _ _ => k _ _)).settled

end Draft

namespace Settled

lemma push {x : Ground C X} (hx : Settled σ x) (Y : Reg ι)
    (p : C.Fits X.bulk Y.bulk) (M : Mats (onFrame Y) (onFrame X)) (hm) (k : InMats C.K M)
    (s : Same (zeroPt C Y) ((x.rescale p).push _ M hm)) :
    Settled σ ((x.rescale p).push _ M hm) :=
  ((Draft.rescale p).andThen (.push _ M hm)).settled
    (fun _ v => (v.rescale p).push _ M hm k) hx s

lemma pull {y : Ground C Y} (hy : Settled σ y) (X : Reg ι)
    (p : C.Fits Y.bulk X.bulk) (M : Mats (onFrame Y) (onFrame X)) (hm) (k : InMats C.K M)
    (s : Same (zeroPt C X) ((y.rescale p).pull _ M hm)) :
    Settled σ ((y.rescale p).pull _ M hm) :=
  ((Draft.rescale p).andThen (.pull _ M hm)).settled
    (fun _ v => (v.rescale p).pull _ M hm k) hy s

end Settled

lemma Draft.stack_right (y : Ground C Y) :
    Draft (C.ratio X.bulk (X.sum Y).bulk) (fun x : Ground C X => stack x y) :=
  (Draft.rescale (fits_inl ..)).andThen (.sum_right _)

lemma Draft.stack_left (x : Ground C X) :
    Draft (C.ratio Y.bulk (X.sum Y).bulk) (fun y : Ground C Y => stack x y) :=
  (Draft.rescale (fits_inr ..)).andThen (.sum_left _)

lemma same_stack {x x' : Ground C X} {y y' : Ground C Y}
    (h : Same x x') (k : Same y y') : Same (stack x y) (stack x' y') :=
  ((Draft.stack_right y).same h).trans ((Draft.stack_left x').same k)

lemma AmbientLattice.Valid.stack {x : Ground C X} {y : Ground C Y} (hx : Valid σ x) (hy : Valid σ y) :
    Valid σ (stack x y) :=
  (hx.rescale (fits_inl ..)).sum (hy.rescale _)

lemma Settled.stack_of_same {x : Ground C X} {y : Ground C Y}
    (hx : Settled σ x) (hy : Settled σ y) (hs : Same (zeroPt C (X.sum Y)) (stack x y)) :
    Settled σ (stack x y) :=
  Draft.settled₂ stack Draft.stack_right Draft.stack_left (fun _ _ => AmbientLattice.Valid.stack) hx hy hs

end OAI.NumberTheory.Transcendence.PeriodBounds
