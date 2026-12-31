module

public import OAI.NumberTheory.Langlands.BTLimit
public import OAI.NumberTheory.Langlands.BT.Frame.FrameEnds

/-! Limiting bounded points via window lattice limits. -/

@[expose] public section

noncomputable section

open Filter hiding map_inf map_sup map_bot

namespace OAI.NumberTheory.Langlands

variable {I : Type*} {X : I → Type*}
  [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, BT (X i)]
  {U : UFrame I} {o x z : ∀ i, X i}

namespace BT.StdBound

theorem eventually_has (h : StdBound U o x) :
    ∀ᶠ f : Frame in atTop, ∀ᶠ i in U.f, f.Has (o i) (x i) := by
  obtain ⟨f,h⟩ := h
  filter_upwards [eventually_ge_atTop f] with g le
  exact h.mono fun _ hi => hi.mono le

theorem inf (hx : StdBound U o x) (hz : StdBound U o z) : StdBound U o (x ⊓ z) := by
  obtain ⟨f,a,b⟩ := (hx.eventually_has.and hz.eventually_has).exists
  exact ⟨f, a.mp (b.mono fun _ hb ha => ha.inf hb)⟩

theorem sup (hx : StdBound U o x) (hz : StdBound U o z) : StdBound U o (x ⊔ z) := by
  obtain ⟨f,a,b⟩ := (hx.eventually_has.and hz.eventually_has).exists
  exact ⟨f, a.mp (b.mono fun _ hb ha => ha.sup hb)⟩

theorem shift (hx : StdBound U o x) (a : ℝ) : StdBound U o (fun i => shift (x i) a) := by
  obtain ⟨f,h⟩ := hx
  exact ⟨f.move a, h.mono fun _ hi => hi.move a⟩

theorem mk (a b : ℝ)
    (h : ∀ᶠ i in U.f, BT.shift (o i) a ≤ x i ∧ x i ≤ BT.shift (o i) b) :
    StdBound U o x := by
  obtain ⟨f,l,r⟩ := Frame.exists_lo_hi a b
  exact ⟨f,h.mono fun _ hi =>
    ⟨(shift_mono_right _ l).trans hi.1, hi.2.trans (shift_mono_right _ r)⟩⟩

theorem self (U : UFrame I) (o : ∀ i, X i) : StdBound U o o :=
  mk 0 0 <| Eventually.of_forall fun _ => by simp

end BT.StdBound

open BT

namespace BTLimit

variable {Y : Type*} [Lattice Y] [Ranked Y] [BT Y]
  {p : Y} {c : I → ℝ} (t : BTLimit U o c p) {f g : Frame}

include t

theorem nonneg : ∀ᶠ i in U.f, 0 ≤ c i := (t.win 1).nonneg

theorem has_reads (x : ∀ i, X i) : ∃ y, t.Reads x y := by
  by_cases h : StdBound U o x
  swap
  · exact ⟨p, fun f hf => (h ⟨f,hf⟩).elim⟩
  let view (f : Frame) := t.win f.w (fun i => f.view (o i) (x i))
  let out (g : Frame) := g.make (view g)
  have small {f g : Frame} (e : f ≤ g) : f.view p (out g) = view f := by
    rw [← Frame.view_layer e]
    unfold out view
    simp_rw [Frame.view_make, t.layer_win (Frame.fits e), Frame.view_layer e]
  have stable {f : Frame} (hf : ∀ᶠ i in U.f, f.Has (o i) (x i)) :
      ∀ᶠ g in atTop, out g = out f := by
    filter_upwards [eventually_ge_atTop f] with g e
    have hf' : f.Has p (out g) := by
      refine (Frame.has_make (view g)).of_segments e (fun l le h => ?_) (fun l le h => ?_)
      · rw [small le]
        exact ((t.win l.w).congr (y := ⊤) (hf.mono fun _ hi => hi.view_top h)).trans (map_top _)
      · rw [small le]
        exact ((t.win l.w).congr (y := ⊥) (hf.mono fun _ hi => hi.view_bot h)).trans (map_bot _)
    rw [← hf'.make_view, small e]
  obtain ⟨f,hf⟩ := h
  refine ⟨out f, fun g hg => ?_⟩
  obtain ⟨_,a,b⟩ := ((stable hf).and (stable hg)).exists
  exact a.symm.trans b

theorem reads_lim (x : ∀ i, X i) : t.Reads x (t.lim x) :=
  Classical.epsilon_spec (t.has_reads x)

theorem lim_frame (h : ∀ᶠ i in U.f, f.Has (o i) (x i)) :
    t.lim x = f.make (t.win f.w (fun i => f.view (o i) (x i))) :=
  t.reads_lim x _ h

theorem has_lim (h : ∀ᶠ i in U.f, f.Has (o i) (x i)) : f.Has p (t.lim x) := by
  rw [t.lim_frame h]
  exact Frame.has_make _

theorem view_lim (h : StdBound U o x) (f : Frame) :
    f.view p (t.lim x) = t.win f.w (fun i => f.view (o i) (x i)) := by
  obtain ⟨g,hg,le⟩ := (h.eventually_has.and (eventually_ge_atTop f)).exists
  rw [← Frame.view_layer le, t.lim_frame hg, Frame.view_make,
    t.layer_win (Frame.fits le)]
  simp_rw [Frame.view_layer le]

theorem lim_make (f : Frame) (u : ∀ i, BTWin (o i) f.w) :
    t.lim (fun i => f.make (u i)) = f.make (t.win f.w u) := by
  have h : ∀ᶠ i in U.f, f.Has (o i) (f.make (u i)) :=
    Eventually.of_forall fun _ => Frame.has_make _
  rw [t.lim_frame h]
  simp_rw [Frame.view_make]

theorem lim_inf (hx : StdBound U o x) (hz : StdBound U o z) :
    t.lim (x ⊓ z) = t.lim x ⊓ t.lim z := by
  obtain ⟨f,h,j⟩ := (hx.eventually_has.and hz.eventually_has).exists
  have m : ∀ᶠ i in U.f, f.Has (o i) ((x ⊓ z) i) := (h.and j).mono fun _ hi => hi.1.inf hi.2
  rw [t.lim_frame h, t.lim_frame j, t.lim_frame m, ← Frame.make_inf, ← map_inf]
  exact congrArg _ ((t.win _).congr ((h.and j).mono fun _ hi => hi.1.view_inf hi.2))

theorem lim_sup (hx : StdBound U o x) (hz : StdBound U o z) :
    t.lim (x ⊔ z) = t.lim x ⊔ t.lim z := by
  obtain ⟨f,h,j⟩ := (hx.eventually_has.and hz.eventually_has).exists
  have m : ∀ᶠ i in U.f, f.Has (o i) ((x ⊔ z) i) := (h.and j).mono fun _ hi => hi.1.sup hi.2
  rw [t.lim_frame h, t.lim_frame j, t.lim_frame m, ← Frame.make_sup, ← map_sup]
  exact congrArg _ ((t.win _).congr ((h.and j).mono fun _ hi => hi.1.view_sup hi.2))

theorem lim_shift (hx : StdBound U o x) (a : ℝ) :
    t.lim (fun i => shift (x i) a) = shift (t.lim x) a := by
  obtain ⟨f,h⟩ := hx
  have m : ∀ᶠ i in U.f, (f.move a).Has (o i) (shift (x i) a) :=
    h.mono fun _ hi => hi.move _
  rw [t.lim_frame h, t.lim_frame m]
  simp_rw [Frame.view_move]
  exact Frame.make_move ..

@[simp] theorem lim_base : t.lim o = p := by
  let f : Frame := ⟨0,1⟩
  have b {i} : f.make (⊥ : BTWin (o i) f.w) = o i := shift_zero _
  have m := t.lim_make f ⊥
  rw [map_bot] at m
  simp_rw [Pi.bot_apply,b] at m
  exact m.trans (shift_zero _)

open scoped Topology

theorem tendsto_gap (hx : StdBound U o x) (hz : StdBound U o z) :
    Tendsto (fun i => c i * gap (x i) (z i)) U.f (𝓝 (gap (t.lim x) (t.lim z))) := by
  obtain ⟨f,h,j⟩ := (hx.eventually_has.and hz.eventually_has).exists
  rw [t.lim_frame h, t.lim_frame j, Frame.gap_make]
  refine (tendsto_const_nhds.mul ((t.win _).tendsto_gap ..)).congr' ?_
  filter_upwards [h,j] with i hi hj
  rw [mul_left_comm, ← Frame.gap_make, hi.make_view, hj.make_view]

theorem tendsto_rdist (hx : StdBound U o x) (hz : StdBound U o z) :
    Tendsto (fun i => c i * rdist (x i) (z i)) U.f (𝓝 (rdist (t.lim x) (t.lim z))) := by
  simp_rw [rdist, mul_add]
  exact (t.tendsto_gap hx hz).add (t.tendsto_gap hz hx)

theorem tendsto_rk (hx : StdBound U o x) :
    Tendsto (fun i => c i * (rk (x i) - rk (o i))) U.f (𝓝 (rk (t.lim x) - rk p)) := by
  simp_rw [← gap_sub_gap_swap, mul_sub]
  simpa only [lim_base] using
    (t.tendsto_gap hx (.self ..)).sub (t.tendsto_gap (.self ..) hx)

theorem tendsto_mass :
    Tendsto (fun i => c i * BT.mass (X i)) U.f (𝓝 (BT.mass Y)) := by
  simpa [t.lim_shift (.self ..), rk_shift] using t.tendsto_rk ((StdBound.self U o).shift 1)

theorem mono (hx : StdBound U o x) (hz : StdBound U o z)
    (h : ∀ᶠ i in U.f, x i ≤ z i) : t.lim x ≤ t.lim z :=
  gap_eq_zero.mp <| tendsto_nhds_unique (t.tendsto_gap hx hz)
    (tendsto_const_nhds.congr' <| h.mono fun _ hi =>
      (mul_eq_zero_of_right _ (gap_eq_zero.mpr hi)).symm)

theorem bound_lim (h : StdBound U o x) : IsScalarBound p (t.lim x) := by
  obtain ⟨_,h⟩ := h
  exact (t.has_lim h).bound

end OAI.NumberTheory.Langlands.BTLimit
