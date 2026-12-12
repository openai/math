module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellRelations
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Fiber

/-!
# Arrow rules on Cell

Rules for Sends, Pushes and Pulls; also changing floor scale via Cell.plate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ShiftedLattice Filter Matrix

variable {ι : Type} [Sound] {W : Env ι} {d : Bulk ι}
    {X Y Z : ThermalReg W.thermalScale} {x x' : Cell W X} {y y' : Cell W Y} {z : Cell W Z}
    {M M' : Mats Y.toFrame X} {N : Mats Z.toFrame Y}

namespace Cell

def plate (x : Cell W X) (p : W.Fits X.bulk d) : Lat W d X.toFrame :=
  x.val.rescale p

lemma plate_self (x : Cell W X) (p : W.Fits X.bulk X.bulk) : x.plate p = x.val :=
  Lat.rescale_self ..

lemma rescale_plate {e : Bulk ι} (x : Cell W X) (p : W.Fits X.bulk d) (q : W.Fits d e) :
    (x.plate p).rescale q = x.plate (p.trans q) :=
  Lat.rescale_rescale ..

lemma plate_le (p : W.Fits X.bulk d) (q : W.Fits d X.bulk) :
    x.plate p ≤ x'.plate p ↔ x ≤ x' :=
  Lat.rescale_le p q

lemma plate_mono (h : x ≤ x') (p : W.Fits X.bulk d) : x.plate p ≤ x'.plate p :=
  Lat.rescale_mono h p

lemma plate_injective (p : W.Fits X.bulk d) (q : W.Fits d X.bulk) :
    Function.Injective (fun x : Cell W X => x.plate p) :=
  (Lat.rescale_injective p q).comp val_injective

lemma plate_sup (x x' : Cell W X) (p : W.Fits X.bulk d) :
    (x ⊔ x').plate p = x.plate p ⊔ x'.plate p :=
  Lat.rescale_sup ..

lemma plate_inf (x x' : Cell W X) (p : W.Fits X.bulk d) :
    (x ⊓ x').plate p = x.plate p ⊓ x'.plate p :=
  Lat.rescale_inf ..

lemma plate_shift (x : Cell W X) (s : ℝ) (p : W.Fits X.bulk d) :
    (shift x s).plate p = shift (x.plate p) s :=
  Lat.rescale_shift ..

lemma small_plate (x : Cell W X) (p : W.Fits X.bulk d) : (x.plate p).Small :=
  x.small.rescale p

lemma vol_plate (x : Cell W X) (p : W.Fits X.bulk d) :
    vol (x.plate p) = liftH (vol x * W.ratio X.bulk d) :=
  Lat.vol_rescale p x.liftH_vol.symm

lemma gap_plate (x x' : Cell W X) (p : W.Fits X.bulk d) :
    gap (x.plate p) (x'.plate p) = liftH (gap x x' * W.ratio X.bulk d) :=
  Lat.gap_rescale p (x.liftH_gap x').symm

lemma call_plate (x x' : Cell W X) (p : W.Fits X.bulk d) (s : ℝ) :
    call (x.plate p) (x'.plate p) s = liftH (call x x' s * W.ratio X.bulk d) :=
  Lat.call_rescale p (x.liftH_call x' s).symm

end Cell

namespace Sends

lemma plate (h : Sends x y M) (q : W.Fits Y.bulk d) :
    (x.plate (h.peer.fits.trans q)).Arrow (y.plate q) M := by
  simpa only [Cell.plate, Lat.rescale_rescale] using h.arrow.rescale q

lemma plate' (h : Sends x y M) (p : W.Fits X.bulk d) :
    (x.plate p).Arrow (y.plate (h.peer.back.trans p)) M :=
  h.plate _

lemma of_plate (k : ComparableDims W.thermalScale X Y) {p : W.Fits X.bulk d} {q : W.Fits Y.bulk d}
    (r : W.Fits d Y.bulk) (h : (x.plate p).Arrow (y.plate q) M) : Sends x y M :=
  ⟨k, by simpa [Cell.plate] using h.rescale r⟩

lemma arrow' (h : Sends x y M) :
    x.val.Arrow (y.val.rescale h.peer.back) M := by
  simpa [Cell.plate] using h.plate h.peer.back

lemma of_arrow' (k : ComparableDims W.thermalScale X Y) (h : x.val.Arrow (y.val.rescale k.back) M) :
    Sends x y M :=
  ⟨k, by simpa using h.rescale k.fits⟩

end Sends

lemma sends_one : Sends x x' 1 ↔ x ≤ x' :=
  ⟨fun h => by simpa only [Lat.rescale_self, Lat.arrow_one_iff, Cell.val_le] using h.arrow, fun h =>
    ⟨ComparableDims.refl _, by simpa only [Lat.rescale_self, Lat.arrow_one_iff, Cell.val_le]⟩⟩

namespace Sends

lemma of_le (h : x ≤ x') : Sends x x' 1 := sends_one.mpr h

lemma refl (x : Cell W X) : Sends x x 1 := of_le le_rfl

lemma trans (h : Sends x y M) (k : Sends y z N) : Sends x z (fun i => N i * M i) :=
  ⟨h.peer.trans k.peer, k.arrow.comp (h.plate k.peer.fits)⟩

lemma pre (h : Sends x y M) (e : x' ≤ x) : Sends x' y M :=
  of_arrow' h.peer (h.arrow'.pre e)

lemma post (h : Sends x y M) (e : y ≤ y') : Sends x y' M :=
  ⟨h.peer, h.arrow.post e⟩

lemma mono (h : Sends x y M) (e : x' ≤ x) (f : y ≤ y') : Sends x' y' M :=
  (h.pre e).post f

lemma congr' (h : Sends x y M) (e : ∀ᶠ i in W.U, M i = M' i) : Sends x y M' :=
  ⟨h.peer, h.arrow.congr e⟩

lemma congr (h : Sends x y M) (e : ∀ i, M i = M' i) : Sends x y M' :=
  h.congr' (.of_forall e)

lemma zero (x : Cell W X) (y : Cell W Y) (k : ComparableDims W.thermalScale X Y) : Sends x y 0 :=
  ⟨k, Lat.arrow_zero ..⟩

lemma add (h : Sends x y M) (k : Sends x y M') : Sends x y (fun i => M i + M' i) :=
  ⟨h.peer, h.arrow.add k.arrow⟩

lemma neg (h : Sends x y M) : Sends x y (fun i => - M i) :=
  ⟨h.peer, h.arrow.neg⟩

lemma sub (h : Sends x y M) (k : Sends x y M') : Sends x y (fun i => M i - M' i) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma shift (h : Sends x y M) (s : ℝ) : Sends (ShiftedLattice.shift x s) (ShiftedLattice.shift y s) M :=
  ⟨h.peer, by
    rw [Cell.val_shift, Cell.val_shift, Lat.rescale_shift]
    exact h.arrow.shift s⟩

end Sends

lemma shift_sends {s : ℝ} : Sends (shift x s) y M ↔ Sends x (shift y (-s)) M :=
  ⟨fun h => by simpa using h.shift (-s), fun h => by simpa using h.shift s⟩

lemma sends_shift {s : ℝ} : Sends x (shift y s) M ↔ Sends (shift x (-s)) y M :=
  ⟨fun h => by simpa using h.shift (-s), fun h => by simpa using h.shift s⟩

lemma sup_sends : Sends (x ⊔ x') y M ↔ Sends x y M ∧ Sends x' y M :=
  ⟨fun h => ⟨h.pre le_sup_left, h.pre le_sup_right⟩, fun h =>
    .of_arrow' h.1.peer (Lat.sup_arrow.mpr ⟨h.1.arrow', h.2.arrow'⟩)⟩

lemma sends_inf : Sends x (y ⊓ y') M ↔ Sends x y M ∧ Sends x y' M :=
  ⟨fun h => ⟨h.post inf_le_left, h.post inf_le_right⟩, fun h =>
    ⟨h.1.peer, Lat.arrow_inf.mpr ⟨h.1.arrow, h.2.arrow⟩⟩⟩

lemma Sends.sup (h : Sends x y M) (k : Sends x' y' M) : Sends (x ⊔ x') (y ⊔ y') M :=
  sup_sends.mpr ⟨h.post le_sup_left, k.post le_sup_right⟩

lemma Sends.inf (h : Sends x y M) (k : Sends x' y' M) : Sends (x ⊓ x') (y ⊓ y') M :=
  sends_inf.mpr ⟨h.pre inf_le_left, k.pre inf_le_right⟩

namespace Pushes

lemma plate (h : Pushes x y M) (q : W.Fits Y.bulk d) :
    (x.plate (h.peer.fits.trans q)).push Y.toFrame M h.surj = y.plate q := by
  rw [Cell.plate, Cell.plate, ← h.push, Lat.rescale_push, Lat.rescale_rescale]

lemma of_plate (k : ComparableDims W.thermalScale X Y) {p : W.Fits X.bulk d} {q : W.Fits Y.bulk d}
    {hs : ∀ i, Surj (M i)} (r : W.Fits d Y.bulk)
    (h : (x.plate p).push Y.toFrame M hs = y.plate q) : Pushes x y M := by
  refine ⟨k, hs, ?_⟩
  simpa [Cell.plate, Lat.rescale_push] using congrArg (fun u => u.rescale r) h

lemma push' (h : Pushes x y M) :
    x.val.push Y.toFrame M h.surj = y.val.rescale h.peer.back := by
  simpa [Cell.plate] using h.plate h.peer.back

lemma of_push' (k : ComparableDims W.thermalScale X Y) {hs : ∀ i, Surj (M i)}
    (h : x.val.push Y.toFrame M hs = y.val.rescale k.back) : Pushes x y M := by
  refine ⟨k, hs, ?_⟩
  rw [← Lat.rescale_push, h, Lat.rescale_rescale, Lat.rescale_self]

lemma sends (h : Pushes x y M) : Sends x y M :=
  ⟨h.peer, Lat.push_le.mp h.push.le⟩

lemma refl (x : Cell W X) : Pushes x x 1 :=
  ⟨ComparableDims.refl _, fun _ => .one, by rw [Lat.rescale_self, Lat.push_one]⟩

lemma trans (h : Pushes x y M) (k : Pushes y z N) : Pushes x z (fun i => N i * M i) := by
  refine ⟨h.peer.trans k.peer, fun i => (k.surj i).mul (h.surj i), ?_⟩
  rw [← k.push, ← h.push, Lat.rescale_push, Lat.rescale_rescale, Lat.push_push]

lemma congr' (h : Pushes x y M) (hs : ∀ i, Surj (M' i)) (e : ∀ᶠ i in W.U, M i = M' i) :
    Pushes x y M' :=
  ⟨h.peer, hs, (Lat.push_congr _ e).symm.trans h.push⟩

lemma congr (h : Pushes x y M) (e : ∀ i, M i = M' i) : Pushes x y M' :=
  funext e ▸ h

lemma out (h : Pushes x y M) (s : Sends x z (fun i => N i * M i)) : Sends y z N := by
  refine ⟨h.peer.symm.trans s.peer, ?_⟩
  rw [← h.push, Lat.rescale_push, Lat.rescale_rescale, Lat.push_arrow]
  exact s.arrow

lemma sends_iff (h : Pushes x y M) :
    Sends y z N ↔ Sends x z (fun i => N i * M i) :=
  ⟨h.sends.trans, h.out⟩

lemma le (h : Pushes x y M) (s : Sends x y' M) : y ≤ y' := by
  rw [← Cell.val_le, ← h.push, Lat.push_le]
  exact s.arrow

lemma le_iff (h : Pushes x y M) : y ≤ y' ↔ Sends x y' M :=
  ⟨h.sends.post, h.le⟩

lemma unique (h : Pushes x y M) (k : Pushes x y' M) : y = y' :=
  Cell.ext (h.push.symm.trans k.push)

lemma mono (h : Pushes x y M) (k : Pushes x' y' M) (e : x ≤ x') : y ≤ y' :=
  h.le (k.sends.pre e)

lemma shift (h : Pushes x y M) (s : ℝ) : Pushes (ShiftedLattice.shift x s) (ShiftedLattice.shift y s) M := by
  refine ⟨h.peer, h.surj, ?_⟩
  rw [Cell.val_shift, Lat.rescale_shift, Lat.push_shift, h.push, Cell.val_shift]

lemma sup (h : Pushes x y M) (k : Pushes x' y' M) : Pushes (x ⊔ x') (y ⊔ y') M := by
  refine ⟨h.peer, h.surj, ?_⟩
  rw [Cell.val_sup, Lat.rescale_sup, Lat.push_sup, h.push, k.push, Cell.val_sup]

lemma of_inverse {U : Mats X.toFrame Y} (e : ∀ i, M i * U i = 1)
    (s : Sends x y M) (t : Sends y x U) : Pushes x y M :=
  ⟨s.peer, fun i => Surj.of_right (e i),
   Lat.push_eq_of_inverse e s.arrow t.arrow'⟩

lemma inverse_sends (h : Pushes x y M) {U : Mats X.toFrame Y}
    (e : ∀ i, U i * M i = 1) : Sends y x U :=
  h.out ((Sends.refl x).congr fun i => (e i).symm)

end Pushes

namespace Pulls

lemma plate (h : Pulls x y M) (p : W.Fits X.bulk d) :
    (y.plate (h.peer.back.trans p)).pull X.toFrame M h.inj = x.plate p := by
  rw [Cell.plate, Cell.plate, ← h.pull, Lat.rescale_pull, Lat.rescale_rescale]

lemma of_plate (k : ComparableDims W.thermalScale X Y) {p : W.Fits X.bulk d} {q : W.Fits Y.bulk d}
    {hs : ∀ i, Inj (M i)} (r : W.Fits d X.bulk)
    (h : (y.plate q).pull X.toFrame M hs = x.plate p) : Pulls x y M := by
  refine ⟨k, hs, ?_⟩
  simpa [Cell.plate, Lat.rescale_pull] using congrArg (fun u => u.rescale r) h

lemma pull' (h : Pulls x y M) :
    y.val.pull X.toFrame M h.inj = x.val.rescale h.peer.fits := by
  simpa [Cell.plate] using h.plate h.peer.fits

lemma of_pull' (k : ComparableDims W.thermalScale X Y) {hs : ∀ i, Inj (M i)}
    (h : y.val.pull X.toFrame M hs = x.val.rescale k.fits) : Pulls x y M := by
  refine ⟨k, hs, ?_⟩
  rw [← Lat.rescale_pull, h, Lat.rescale_rescale, Lat.rescale_self]

lemma sends (h : Pulls x y M) : Sends x y M :=
  .of_arrow' h.peer (Lat.le_pull.mp h.pull.ge)

lemma refl (x : Cell W X) : Pulls x x 1 :=
  ⟨ComparableDims.refl _, fun _ => .one, by rw [Lat.rescale_self, Lat.pull_one]⟩

lemma trans (h : Pulls x y M) (k : Pulls y z N) : Pulls x z (fun i => N i * M i) := by
  refine ⟨h.peer.trans k.peer, fun i => (k.inj i).mul (h.inj i), ?_⟩
  rw [← h.pull, ← k.pull, Lat.rescale_pull, Lat.rescale_rescale, Lat.pull_pull]

lemma congr' (h : Pulls x y M) (hs : ∀ i, Inj (M' i)) (e : ∀ᶠ i in W.U, M i = M' i) :
    Pulls x y M' :=
  ⟨h.peer, hs, (Lat.pull_congr _ e).symm.trans h.pull⟩

lemma congr (h : Pulls x y M) (e : ∀ i, M i = M' i) : Pulls x y M' :=
  funext e ▸ h

lemma via (h : Pulls y z N) (s : Sends x z (fun i => N i * M i)) : Sends x y M := by
  apply Sends.of_arrow' (s.peer.trans h.peer.symm)
  rw [← h.pull, Lat.rescale_pull, Lat.rescale_rescale, Lat.arrow_pull]
  exact s.arrow'

lemma sends_iff (h : Pulls y z N) :
    Sends x y M ↔ Sends x z (fun i => N i * M i) :=
  ⟨fun e => e.trans h.sends, h.via⟩

lemma le (h : Pulls x y M) (s : Sends x' y M) : x' ≤ x := by
  rw [← Cell.val_le, ← h.pull, Lat.le_pull]
  exact s.arrow'

lemma le_iff (h : Pulls x y M) : x' ≤ x ↔ Sends x' y M :=
  ⟨h.sends.pre, h.le⟩

lemma unique (h : Pulls x y M) (k : Pulls x' y M) : x = x' :=
  Cell.ext (h.pull.symm.trans k.pull)

lemma mono (h : Pulls x y M) (k : Pulls x' y' M) (e : y ≤ y') : x ≤ x' :=
  k.le (h.sends.post e)

lemma shift (h : Pulls x y M) (s : ℝ) : Pulls (ShiftedLattice.shift x s) (ShiftedLattice.shift y s) M := by
  refine ⟨h.peer, h.inj, ?_⟩
  rw [Cell.val_shift, Lat.rescale_shift, Lat.pull_shift, h.pull, Cell.val_shift]

lemma inf (h : Pulls x y M) (k : Pulls x' y' M) : Pulls (x ⊓ x') (y ⊓ y') M := by
  refine ⟨h.peer, h.inj, ?_⟩
  rw [Cell.val_inf, Lat.rescale_inf, Lat.pull_inf, h.pull, k.pull, Cell.val_inf]

lemma of_inverse {U : Mats X.toFrame Y} (e : ∀ i, U i * M i = 1)
    (s : Sends x y M) (t : Sends y x U) : Pulls x y M :=
  ⟨s.peer, fun i => Inj.of_left (e i),
   Lat.pull_eq_of_inverse e s.arrow' t.arrow⟩

lemma inverse_sends (h : Pulls x y M) {U : Mats X.toFrame Y}
    (e : ∀ i, M i * U i = 1) : Sends y x U :=
  h.via ((Sends.refl y).congr fun i => (e i).symm)

end Pulls

variable {U : Mats X.toFrame Y}

lemma Pushes.pulls (h : Pushes x y M) (e : ∀ i, U i * M i = 1) : Pulls x y M :=
  .of_inverse e h.sends (h.inverse_sends e)

lemma Pushes.inverse (h : Pushes x y M) (e : ∀ i, U i * M i = 1) : Pushes y x U :=
  .of_inverse e (h.inverse_sends e) h.sends

lemma Pulls.pushes (h : Pulls x y M) (e : ∀ i, M i * U i = 1) : Pushes x y M :=
  .of_inverse e h.sends (h.inverse_sends e)

lemma Pulls.inverse (h : Pulls x y M) (e : ∀ i, M i * U i = 1) : Pulls y x U :=
  .of_inverse e (h.inverse_sends e) h.sends

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
