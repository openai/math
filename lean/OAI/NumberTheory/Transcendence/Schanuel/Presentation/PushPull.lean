module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellMaps
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.LatticeMaps

/-!
# Existence and metric behavior of Pushes and Pulls

* Given one push pair for a matrix, pushes exist for all source cells,
  nonexpanding with dimension factor.
* In particular, `BoundedSurj` suffices, via the action at the origin.
* Similarly for pull.

Key: push on lattices shrinks calls, and thus preserves the Same relation
(relation of belonging to the same L²-component).
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ShiftedLattice Filter Matrix MeasureTheory

variable {ι : Type} [Sound] {W : Env ι}

namespace Lat
variable {d e : Bulk ι} {X Y : Frame ι} {x x' : Lat W d X} {y y' : Lat W d Y}

lemma thin_rescale (h : Thin x x') (p : W.Fits d e) :
    Thin (x.rescale p) (x'.rescale p) := by
  obtain ⟨f,hf,b⟩ := h
  exact ⟨_, hf.mul_const _, fun s hs => call_rescale_le p (b s hs)⟩

lemma same_rescale (h : Same x x') (p : W.Fits d e) :
    Same (x.rescale p) (x'.rescale p) :=
  ⟨thin_rescale h.1 p, thin_rescale h.2 p⟩

lemma thin_push (h : Thin x x') (Y : Frame ι) (M : Mats Y X) (hs : ∀ i, Surj (M i)) :
    Thin (x.push Y M hs) (x'.push Y M hs) := by
  obtain ⟨f,hf,b⟩ := h
  exact ⟨f,hf,fun s hs => (call_push ..).trans (b s hs)⟩

lemma same_push (h : Same x x') (Y : Frame ι) (M : Mats Y X) (hs : ∀ i, Surj (M i)) :
    Same (x.push Y M hs) (x'.push Y M hs) :=
  ⟨thin_push h.1 _ _ _, thin_push h.2 _ _ _⟩

lemma thin_pull (h : Thin y y') (X : Frame ι) (M : Mats Y X) (hs : ∀ i, Inj (M i)) :
    Thin (y.pull X M hs) (y'.pull X M hs) := by
  obtain ⟨f,hf,b⟩ := h
  exact ⟨f,hf,fun s hs => (call_pull ..).trans (b s hs)⟩

lemma same_pull (h : Same y y') (X : Frame ι) (M : Mats Y X) (hs : ∀ i, Inj (M i)) :
    Same (y.pull X M hs) (y'.pull X M hs) :=
  ⟨thin_pull h.1 _ _ _, thin_pull h.2 _ _ _⟩

lemma thin_sum (h : Thin x x') (k : Thin y y') : Thin (x.sum y) (x'.sum y') := by
  obtain ⟨f,hf,b⟩ := h
  obtain ⟨g,hg,c⟩ := k
  refine ⟨fun s => f s + g s, hf.add hg, fun s hs => ?_⟩
  rw [call_sum, map_add]
  exact add_le_add (b s hs) (c s hs)

lemma same_sum (h : Same x x') (k : Same y y') : Same (x.sum y) (x'.sum y') :=
  ⟨thin_sum h.1 k.1, thin_sum h.2 k.2⟩

end Lat

variable {X Y : ThermalReg W.thermalScale} {x x' : Cell W X} {y y' : Cell W Y}
    {M : Mats Y.toFrame X} {N : Mats X.toFrame Y} {r : ℝ}

namespace Sends

lemma of_shift (h : ∀ s : ℝ, 0 < s → Sends x (ShiftedLattice.shift y s) M) : Sends x y M :=
  ⟨(h 1 one_pos).peer, Lat.Arrow.of_shift fun s hs => (h s hs).arrow⟩

lemma of_shift_gt (h : ∀ s, r < s → Sends x (ShiftedLattice.shift y s) M) :
    Sends x (ShiftedLattice.shift y r) M :=
  ⟨(h _ (lt_add_one r)).peer, Lat.Arrow.of_shift_gt fun s hs => (h s hs).arrow⟩

lemma smul (h : Sends x y M) {c : ι → ℂ} (hc : Toll W (fun i => ‖c i‖) r) :
    Sends x (ShiftedLattice.shift y r) (fun i => c i • M i) :=
  ⟨h.peer, h.arrow.of_toll hc⟩

lemma smul_zero (h : Sends x y M) {c : ι → ℂ} (hc : Toll W (fun i => ‖c i‖) 0) :
    Sends x y (fun i => c i • M i) := by simpa using h.smul hc

lemma origin (p : ComparableDims W.thermalScale X Y) (h : Fare W M r) :
    Sends (cellO W X) (ShiftedLattice.shift (cellO W Y) r) M := by
  refine ⟨p, ?_⟩
  rw [Cell.val_shift, val_cellO, val_cellO]
  exact Floor.arrow_origin (W := W) X Y p.fits h

end Sends

namespace Pushes

lemma of_same (x : Cell W X) (p : ComparableDims W.thermalScale X Y) (hs : ∀ i, Surj (M i))
    (h : Same (origin W Y) ((x.plate p.fits).push Y.toFrame M hs)) :
    ∃ y : Cell W Y, Pushes x y M :=
  ⟨⟨⟨_, h⟩, (x.small_plate p.fits).push _ _ _⟩, p, hs, rfl⟩

lemma exists_all (h : Pushes x y M) (x' : Cell W X) : ∃ y' : Cell W Y, Pushes x' y' M := by
  refine of_same x' h.peer h.surj (y.same.trans ?_)
  rw [← h.push]
  exact Lat.same_push (Lat.same_rescale (x.same.symm.trans x'.same) _) _ _ _

/-- Existence given witnesses bounding the image above and below. -/
lemma exists_sandwich (e : ∀ i, M i * N i = 1) (u : Sends x y M) (l : Sends y' x' N)
    (a : Cell W X) : ∃ b : Cell W Y, Pushes a b M := by
  let hs := fun i => Surj.of_right (e i)
  let f (t : Cell W X) := (t.plate u.peer.fits).push Y.toFrame M hs
  have s (t t' : Cell W X) : Same (f t) (f t') :=
    Lat.same_push (Lat.same_rescale (t.same.symm.trans t'.same) _) _ _ _
  have U : f x ≤ y.val := Lat.push_le.mpr u.arrow
  have L : y'.val ≤ f x' :=
    ((Lat.arrow_push _ Y.toFrame M hs).comp l.arrow').congr (.of_forall e)
  exact of_same a u.peer hs
    ⟨(y.same.1.trans (.of_le U)).trans (s x a).1,
      (s a x').1.trans ((Thin.of_le L).trans y'.same.2)⟩

lemma strip_sandwich (h : Pushes x y M)
    (e : ∀ i, M i * N i = 1)
    (u : Sends x (ShiftedLattice.shift y' r) M)
    (l : Sends y' (ShiftedLattice.shift x r) N) :
    Strip y y' r :=
  ⟨h.le u, sends_one.mp ((l.trans (h.shift r).sends).congr e)⟩

lemma strip (h : Pushes x y M) (k : Pushes x' y' M)
    (L : Strip x x' r) : Strip y y' r :=
  ⟨h.mono (k.shift r) L.1, k.mono (h.shift r) L.2⟩

end Pushes

namespace Pulls

lemma of_same (y : Cell W Y) (p : ComparableDims W.thermalScale X Y) (hs : ∀ i, Inj (M i))
    (h : Same (origin W X) ((y.plate p.back).pull X.toFrame M hs)) :
    ∃ x : Cell W X, Pulls x y M :=
  ⟨⟨⟨_, h⟩, (y.small_plate p.back).pull _ _ _⟩, p, hs, rfl⟩

lemma exists_all (h : Pulls x y M) (y' : Cell W Y) : ∃ x' : Cell W X, Pulls x' y' M := by
  refine of_same y' h.peer h.inj (x.same.trans ?_)
  rw [← h.pull]
  exact Lat.same_pull (Lat.same_rescale (y.same.symm.trans y'.same) _) _ _ _

lemma exists_sandwich (e : ∀ i, N i * M i = 1) (l : Sends x y M) (u : Sends y' x' N)
    (b : Cell W Y) : ∃ a : Cell W X, Pulls a b M := by
  let hs := fun i => Inj.of_left (e i)
  let f (t : Cell W Y) := (t.plate l.peer.back).pull X.toFrame M hs
  have s (t t' : Cell W Y) : Same (f t) (f t') :=
    Lat.same_pull (Lat.same_rescale (t.same.symm.trans t'.same) _) _ _ _
  have L : x.val ≤ f y := Lat.le_pull.mpr l.arrow'
  have U : f y' ≤ x'.val :=
    (u.arrow.comp (Lat.pull_arrow _ X.toFrame M hs)).congr (.of_forall e)
  exact of_same b l.peer hs
    ⟨(x'.same.1.trans (.of_le U)).trans (s y' b).1,
      (s b y).1.trans ((Thin.of_le L).trans x.same.2)⟩

lemma strip_sandwich (h : Pulls x y M)
    (e : ∀ i, N i * M i = 1)
    (l : Sends x' (ShiftedLattice.shift y r) M)
    (u : Sends y (ShiftedLattice.shift x' r) N) :
    Strip x x' r :=
  ⟨sends_one.mp ((h.sends.trans u).congr e), (h.shift r).le l⟩

lemma strip (h : Pulls x y M) (k : Pulls x' y' M)
    (L : Strip y y' r) : Strip x x' r :=
  ⟨h.mono (k.shift r) L.1, k.mono (h.shift r) L.2⟩

end Pulls

namespace BoundedSurj

lemma exists_push (h : BoundedSurj W.thermalScale X Y M r) (x : Cell W X) :
    ∃ y : Cell W Y, Pushes x y M := by
  obtain ⟨N,e,H⟩ := h.has_right
  exact Pushes.exists_sandwich e (.origin h.peer h.fare) (.origin h.peer.symm H) x

/-- Pushforward of a cell. -/
def push (h : BoundedSurj W.thermalScale X Y M r) (x : Cell W X) : Cell W Y :=
  (h.exists_push x).choose

lemma pushes (h : BoundedSurj W.thermalScale X Y M r) (x : Cell W X) : Pushes x (h.push x) M :=
  (h.exists_push x).choose_spec

lemma push_mono (h : BoundedSurj W.thermalScale X Y M r) : Monotone h.push :=
  fun _ _ => (h.pushes _).mono (h.pushes _)

lemma strip_origin (h : BoundedSurj W.thermalScale X Y M r) :
    Strip (h.push (cellO W X)) (cellO W Y) r := by
  obtain ⟨N,e,H⟩ := h.has_right
  exact (h.pushes _).strip_sandwich e (.origin h.peer h.fare) (.origin h.peer.symm H)

lemma push_sup (h : BoundedSurj W.thermalScale X Y M r) (x x' : Cell W X) :
    h.push (x ⊔ x') = h.push x ⊔ h.push x' :=
  (h.pushes _).unique ((h.pushes _).sup (h.pushes _))

lemma push_shift (h : BoundedSurj W.thermalScale X Y M r) (x : Cell W X) (s : ℝ) :
    h.push (shift x s) = shift (h.push x) s :=
  (h.pushes _).unique ((h.pushes _).shift s)

lemma push_origin (h : BoundedSurj W.thermalScale X Y M 0) : h.push (cellO W X) = cellO W Y :=
  strip_zero.mp h.strip_origin

lemma pushes_origin (h : BoundedSurj W.thermalScale X Y M 0) :
    Pushes (cellO W X) (cellO W Y) M :=
  h.push_origin ▸ h.pushes _

end BoundedSurj

namespace BoundedInj

lemma exists_pull (h : BoundedInj W.thermalScale X Y M r) (y : Cell W Y) :
    ∃ x : Cell W X, Pulls x y M := by
  obtain ⟨N,e,H⟩ := h.has_left
  exact Pulls.exists_sandwich e (.origin h.peer h.fare) (.origin h.peer.symm H) y

/-- Pullback of a cell. -/
def pull (h : BoundedInj W.thermalScale X Y M r) (y : Cell W Y) : Cell W X :=
  (h.exists_pull y).choose

lemma pulls (h : BoundedInj W.thermalScale X Y M r) (y : Cell W Y) : Pulls (h.pull y) y M :=
  (h.exists_pull y).choose_spec

lemma pull_mono (h : BoundedInj W.thermalScale X Y M r) : Monotone h.pull :=
  fun _ _ => (h.pulls _).mono (h.pulls _)

lemma strip_origin (h : BoundedInj W.thermalScale X Y M r) :
    Strip (h.pull (cellO W Y)) (cellO W X) r := by
  obtain ⟨N,e,H⟩ := h.has_left
  exact (h.pulls _).strip_sandwich e (.origin h.peer h.fare) (.origin h.peer.symm H)

lemma pull_inf (h : BoundedInj W.thermalScale X Y M r) (y y' : Cell W Y) :
    h.pull (y ⊓ y') = h.pull y ⊓ h.pull y' :=
  (h.pulls _).unique ((h.pulls _).inf (h.pulls _))

lemma pull_shift (h : BoundedInj W.thermalScale X Y M r) (y : Cell W Y) (s : ℝ) :
    h.pull (shift y s) = shift (h.pull y) s :=
  (h.pulls _).unique ((h.pulls _).shift s)

lemma pull_origin (h : BoundedInj W.thermalScale X Y M 0) : h.pull (cellO W Y) = cellO W X :=
  strip_zero.mp h.strip_origin

lemma pulls_origin (h : BoundedInj W.thermalScale X Y M 0) :
    Pulls (cellO W X) (cellO W Y) M :=
  h.pull_origin ▸ h.pulls _

end BoundedInj

/-! ## Metric estimates -/

lemma Pushes.call_le (h : Pushes x y M) (k : Pushes x' y' M) (s : ℝ) :
    call y y' s ≤ call x x' s * W.ratio X.bulk Y.bulk := by
  rw [← liftH_le (H := RealGerm W.U), Cell.liftH_call, ← Cell.call_plate _ _ h.peer.fits,
    ← h.push, ← k.push]
  exact Lat.call_push ..

lemma Pulls.call_le (h : Pulls x y M) (k : Pulls x' y' M) (s : ℝ) :
    call x x' s ≤ call y y' s * W.ratio Y.bulk X.bulk := by
  rw [← liftH_le (H := RealGerm W.U), Cell.liftH_call, ← Cell.call_plate _ _ h.peer.back,
    ← h.pull, ← k.pull]
  exact Lat.call_pull ..

private lemma dist_sq_of_call (h : ∀ s, call y y' s ≤ call x x' s * r)
    (k : ∀ s, call y' y s ≤ call x' x s * r) :
    dist y y' ^ 2 ≤ dist x x' ^ 2 * r := by
  rw [Priced.dist_sq, Priced.dist_sq, mul_assoc, ← integral_mul_const]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine integral_mono ((integrable_call ..).add (integrable_call ..))
    (((integrable_call ..).add (integrable_call ..)).mul_const _) ?_
  intro s
  exact (add_le_add (h s) (k s)).trans_eq (add_mul ..).symm

lemma Pushes.dist_sq_le (h : Pushes x y M) (k : Pushes x' y' M) :
    dist y y' ^ 2 ≤ dist x x' ^ 2 * W.ratio X.bulk Y.bulk :=
  dist_sq_of_call (h.call_le k) (k.call_le h)

lemma Pulls.dist_sq_le (h : Pulls x y M) (k : Pulls x' y' M) :
    dist x x' ^ 2 ≤ dist y y' ^ 2 * W.ratio Y.bulk X.bulk :=
  dist_sq_of_call (h.call_le k) (k.call_le h)

lemma Pushes.dist_le (h : Pushes x y M) (k : Pushes x' y' M) :
    dist y y' ≤ Real.sqrt (W.ratio X.bulk Y.bulk) * dist x x' := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt h.peer.ratio_pos.le, mul_comm]
  exact h.dist_sq_le k

lemma Pulls.dist_le (h : Pulls x y M) (k : Pulls x' y' M) :
    dist x x' ≤ Real.sqrt (W.ratio Y.bulk X.bulk) * dist y y' := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt h.peer.symm.ratio_pos.le, mul_comm]
  exact h.dist_sq_le k

lemma BoundedSurj.lipschitz_push (h : BoundedSurj W.thermalScale X Y M r) :
    LipschitzWith ⟨Real.sqrt (W.ratio X.bulk Y.bulk), Real.sqrt_nonneg _⟩ h.push :=
  .of_dist_le_mul fun _ _ => (h.pushes _).dist_le (h.pushes _)

lemma BoundedInj.lipschitz_pull (h : BoundedInj W.thermalScale X Y M r) :
    LipschitzWith ⟨Real.sqrt (W.ratio Y.bulk X.bulk), Real.sqrt_nonneg _⟩ h.pull :=
  .of_dist_le_mul fun _ _ => (h.pulls _).dist_le (h.pulls _)

lemma BoundedSurj.continuous_push (h : BoundedSurj W.thermalScale X Y M r) : Continuous h.push :=
  h.lipschitz_push.continuous

lemma BoundedInj.continuous_pull (h : BoundedInj W.thermalScale X Y M r) : Continuous h.pull :=
  h.lipschitz_pull.continuous

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
