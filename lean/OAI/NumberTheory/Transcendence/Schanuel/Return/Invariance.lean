module

public import OAI.NumberTheory.Transcendence.Schanuel.Return.Bounds
public import OAI.NumberTheory.Transcendence.Schanuel.Return.Construction
public import OAI.NumberTheory.Transcendence.Schanuel.FullRegister.Lifts

/-!
# Preservation of custody

We prove `BoundsStable`. This applies the recurrence machinery to the full-width
projection. For maintaining localization, we establish a channel between tight
stops: these stops are themselves *metric* fixed points by commutation with
scalar dilations (even exponentially large in k, or exponentially small).
The stops need not themselves be marker-normal: since a marker-normal seat
lies between them in the actual order, *any* marker-normal point lies
between them in the actual order if it does so in the metric order.

Our paints preserve Maxwell and liftability on padded inputs,
but we have to check that the same
holds for painting followed by normalization and taking limits.
-/

public section
namespace OAI.NumberTheory.Transcendence.Schanuel.Return

open Growth LimitState Register FullRegister
open scoped Alphabet

variable [StateSpace.Facts]
variable {ι α β : Type} {M : DigitScale ι}
variable [Finite α] [Finite β]

section

variable [DigitScale.Facts]

/-- Closedness of Maxwell under metric limits into the marker normal class. -/
theorem maxwell_closed {a : ℕ → FullRegister M α} {x : FullRegister M α}
    (hl : SqLim a x) (hx : Here (marker M α) x)
    (hb : ∀ n, Band 0 1 (a n)) (ha : ∀ n, Maxwell M (a n)) :
    Maxwell M x := by
  classical
  rw [maxwell_iff]
  intro z hz
  let g : Matrix α α (MovingFlags.UltraGerm M.U ℂ) := z • 1
  have hp : SqLim (fun n => push g (a n)) (push g x) :=
    hl.mono (fun n => sq_push g ..)
  have h : SqLE (push g x) x := SqLE.of_lim hp hl (fun n =>
    SqLE.of_le ((push_le (hb n).lower).mpr (ha n z hz)))
  -- Extract using softness through the marker.
  have hm : push g (marker M α) ≤ marker M α :=
    (push_le (band_marker M α).lower).mpr (maxwell_marker M α z hz)
  rw [← push_le hx.band.lower]
  exact h.le ((hx.normal.back (M.quasi_q _ g) 0).soft'.trans
    ((Soft.of_le hm).trans hx.normal.soft))

end

variable [Microstates.Ready] {s : RotationTree ι GaussianGL → Prop}

/-- Closedness of liftability, sequence form. -/
theorem liftable_closed [Microstates.GLAction] {a : ℕ → FullRegister M α} {x : FullRegister M α}
    (hl : SqLim a x) (ha : ∀ n, Liftable (a n)) :
    Liftable x :=
  liftable_of_approx x fun ε hε =>
    let ⟨n,hn⟩ := (hl ε hε).exists
    ⟨_, ha n, hn⟩

/-- Custody within a channel guarded by fixed stops. -/
structure Canal (lo hi x : FullRegister M α) : Prop where
  regBounds : RegisterBounds x
  lower : lo ≤ x
  upper : x ≤ hi

variable [DigitScale.Facts] [Microstates.GLAction]

section

variable {x y lo hi : FullRegister M α}

omit [Microstates.GLAction] in
theorem Canal.to (hx : Canal lo hi x) (l : Tight lo) (u : Tight hi)
    (hy : Here (marker M α) y) (my : Maxwell M y) (py : Liftable y)
    (hl : SqLE lo y) (hu : SqLE y hi) :
    Canal lo hi y :=
  have n := hx.regBounds.here.normal₂ hy
  have a := n.stop_le hx.lower hl
  have b := n.le_stop hx.upper hu
  ⟨⟨hy, l.between u a b, my, py⟩, a, b⟩

theorem kept_canal (l : Tight lo) (u : Tight hi) :
    ClosedDomain {x | Canal lo hi x} where
  regBounds h := h.regBounds
  closed {v _} h hy lim :=
    have h : ∀ n, Canal lo hi (v n) := h
    (h 0).to l u hy
      (maxwell_closed lim hy (fun n => (h n).regBounds.band) (fun n => (h n).regBounds.maxwell))
      (liftable_closed lim (fun n => (h n).regBounds.liftable))
      (SqLE.of_lim (.const lo) lim (fun n => .of_le (h n).lower))
      (SqLE.of_lim lim (.const hi) (fun n => .of_le (h n).upper))

end

variable [Microstates.RepDistance]

section

variable {x y lo hi : FullRegister M α}

private theorem custInf [Microstates.Paired] (hx : RegisterBounds x) (hy : RegisterBounds y) :
    RegisterBounds (x ⊓ y) :=
  ⟨hx.here.inf hy.here, hx.tight.inf hy.tight, hx.maxwell.inf hy.maxwell,
    hx.liftable.inf hy.liftable hx.band hy.band⟩

theorem RegisterBounds.geo (hx : RegisterBounds x) (hy : RegisterBounds y) (t) :
    RegisterBounds (geo x y t) :=
  ⟨hx.here.geo hy.here _, hx.tight.geo hy.tight _, hx.maxwell.geo hy.maxwell _,
    hx.liftable.geo hy.liftable _⟩

theorem Canal.geo (hx : Canal lo hi x) (hy : Canal lo hi y) (t) :
    Canal lo hi (geo x y t) :=
  ⟨hx.regBounds.geo hy.regBounds _, le_geo hx.lower hy.lower _, geo_le hx.upper hy.upper _⟩

end

section

variable {x lo hi : FullRegister M α} {y lo' hi' : FullRegister M β}

omit [DigitScale.Facts] [Microstates.GLAction] [Microstates.RepDistance] in
private theorem regBounds_iff :
    RegisterBounds x ↔ Here (marker M α) x ∧ Tight x ∧ Maxwell M x ∧ Liftable x :=
  ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩, fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

theorem regBounds_pair : RegisterBounds (pair x y) ↔ RegisterBounds x ∧ RegisterBounds y := by
  rw [regBounds_iff, regBounds_iff, regBounds_iff, ← pair_marker, here_pair,
    tight_pair, maxwell_pair, liftable_pair_iff]
  tauto

omit [DigitScale.Facts] [Microstates.GLAction] [Microstates.RepDistance] in
private theorem canal_iff :
    Canal lo hi x ↔ RegisterBounds x ∧ lo ≤ x ∧ x ≤ hi :=
  ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩, fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

theorem canal_pair :
    Canal (pair lo lo') (pair hi hi') (pair x y) ↔ Canal lo hi x ∧ Canal lo' hi' y := by
  rw [canal_iff, canal_iff, canal_iff, regBounds_pair, pair_le_pair, pair_le_pair]
  tauto

end

variable [Microstates.Paired]

theorem liftable_paint {p : RotationTree ι GaussianGL} {x : FullRegister M (α ⊕ α)}
    (hp : p.Limited (BoundedGaussianGL M)) (hx : Padded x) (hl : Liftable x) :
    Liftable (paint p x) := by
  classical
  let := Fintype.ofFinite α
  refine (paint_prop (fun x => Padded x ∧ Liftable x) ?_ ?_ ?_ hp hx.band ⟨hx, hl⟩).2
  · rintro g x hg ⟨hx, hl⟩
    rw [rotor_eq hg hx]
    exact ⟨hx.turn (Twin.wire_wide hg), hl.turn hx (Twin.wire_wide hg)⟩
  · rintro x y hx hy t
    exact ⟨hx.1.vgeo hy.1 t, hx.2.vgeo hy.2 t⟩
  · intro u d h
    exact ⟨d.padded_of_rim (fun z => (h z).1) _, liftable_of_rim d (fun z => (h z).2) _⟩

section

attribute [local instance] free_mantle

variable {x lo hi r : FullRegister M (α ⊕ α)}

/-- Projection preserves custody between tight, metrically fixed stops. -/
theorem Canal.press (hx : Canal lo hi x) (hw : Modest M s)
    (l : Tight lo) (u : Tight hi) (fl : MetricFixed s lo) (fu : MetricFixed s hi)
    (hr : Here (marker M (α ⊕ α)) r) (fr : MetricFixed s r) :
    Canal lo hi (press s r x) := by
  have e : Seat s r := ⟨hr.band, fr⟩
  have here {a} (ha : Here r a) : Here (marker M (α ⊕ α)) a :=
    ⟨ha.band, hr.normal.trans ha.normal⟩
  refine e.press_prop_here (Canal lo hi) ⟨hx.regBounds.band, hr.normal₂ hx.regBounds.here⟩
    (fun _ ha h => (kept_canal l u).closed h (here ha))
    (fun _ _ => Canal.geo) ?_ hx
  intro p hp a b _ h hb zero
  classical
  let := Fintype.ofFinite α
  have pa := h.regBounds.tight.padded
  refine h.to l u (here hb) ?_
    ((liftable_paint (hw p hp) pa h.regBounds.liftable).congr_sq zero) ?_ ?_
  · exact maxwell_closed (.of_sq_zero zero) (here hb) (fun _ => paint_band p pa.band)
      (fun _ => maxwell_paint (hw p hp) pa h.regBounds.maxwell)
  · exact (SqLE.of_eq (sq_backwards (fl p hp))).trans
      ((SqLE.of_le (paint_mono p h.lower)).trans (SqLE.of_eq zero))
  · exact (SqLE.of_eq (sq_backwards zero)).trans
      ((SqLE.of_le (paint_mono p h.upper)).trans (SqLE.of_eq (fu p hp)))

end

private theorem canals [Facts]
    {a b q m : FullRegister M α}
    (hs : Charged s) (hw : Modest M s) (hf : MetricFixed s (pair a b))
    (ha : RegisterBounds a) (hb : RegisterBounds b) (hq : RegisterBounds q) (hm : RegisterBounds m) :
    ∃ t u : Set (FullRegister M α), ClosedDomain t ∧ ClosedDomain u ∧ a ∈ t ∧ b ∈ u ∧ q ∈ t ∧ m ∈ u ∧
      ∀ x ∈ t, ∀ y ∈ u,
        (fit s (pair a b) x y).1 ∈ t ∧ (fit s (pair a b) x y).2 ∈ u := by
  classical
  let := Fintype.ofFinite α
  have hr := regBounds_pair.mpr ⟨ha, hb⟩
  -- Stops are common scalar dilations of the two sides, using O(k) bits.
  obtain ⟨d,hd,bx,by'⟩ := hr.tight.common (regBounds_pair.mpr ⟨hq, hm⟩).tight
  obtain ⟨ba,bb⟩ := boxed_pair.mp bx
  obtain ⟨bq,bm⟩ := boxed_pair.mp by'
  let l (x : FullRegister M α) : FullRegister M α := FullRegister.turn ((M.dy (d+d))⁻¹ • 1) x
  let u (x : FullRegister M α) : FullRegister M α := FullRegister.turn (M.dy (d+d) • 1) x
  have eu := (hd.add hd).dyGL α
  have el := eu.symm
  have l₁ : Tight (l a) := ha.tight.turn el
  have l₂ : Tight (l b) := hb.tight.turn el
  have u₁ : Tight (u a) := ha.tight.turn eu
  have u₂ : Tight (u b) := hb.tight.turn eu
  have canal {x y : FullRegister M α} (bx : Boxed d x) (by' : Boxed d y) (cy : RegisterBounds y) :
      Canal (l x) (u x) y :=
    canal_iff.mpr ⟨cy, boxed_frame hd.fringe bx by'⟩
  refine ⟨_, _, kept_canal l₁ u₁, kept_canal l₂ u₂,
    canal ba ba ha, canal bb bb hb, canal ba bq hq, canal bb bm hm, ?_⟩
  -- Since stops are fixed metrically, the pair projection preserves the channel.
  intro x hx y hy
  have cxy := canal_pair.mpr ⟨hx, hy⟩
  apply canal_pair.mp
  rw [(projectionLaws M).pair_fit hs ⟨hr.band, hf⟩ ⟨a, b, rfl⟩
    ⟨cxy.regBounds.band, hr.here.normal₂ cxy.regBounds.here⟩]
  exact cxy.press hw (tight_pair.mpr ⟨l₁, l₂⟩) (tight_pair.mpr ⟨u₁, u₂⟩)
    (fast_turn_pair hw eu.wide.symm ha.tight.padded hb.tight.padded hf)
    (fast_turn_pair hw eu.wide ha.tight.padded hb.tight.padded hf)
    hr.here hf

omit [StateSpace.Facts] [Microstates.Ready] in
theorem BoundsStable.of_estimates [Facts] : BoundsStable where
  regBounds_inf := custInf
  regBounds_kept := canals

end OAI.NumberTheory.Transcendence.Schanuel.Return
