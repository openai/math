module
public import OAI.NumberTheory.ShaFiniteness.Rebuild.Bin
public import OAI.NumberTheory.ShaFiniteness.FS.Exact
public import OAI.NumberTheory.ShaFiniteness.Bin.Patch

/-!
# Slot intervals
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FS.Bin
open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR WC Stage.Obj
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

variable {D : Script} [TapeTheory] {S : FS D} (b : S.Bin) (s : S.menu)

abbrev vLo := S.view s b.lo
abbrev vHi := S.view s b.hi

theorem vLe : b.vLo s ≤ b.vHi s :=
  (S.tie.view_le_view s b.fine_lo.good b.fine_hi.good).mpr b.le

abbrev spanObj := (b.vLo s).interval (b.vHi s)

abbrev part := (b.vLo s).part (b.vHi s)
abbrev pre := (b.vLo s).pre (b.vHi s)

/-- View on the bin. -/
def view (X : S.tape.Cut) : (b.spanObj s).Cut := b.part s (S.view s X)

theorem vLo_le_pre (U) : b.vLo s ≤ b.pre s U := Cut.le_pre _ _ (b.vLe s) U
theorem pre_le_vHi (U) : b.pre s U ≤ b.vHi s := Cut.pre_le ..

theorem len_pre (U) : len (b.pre s U) = len U + len (b.vLo s) := by
  rw [pre,Cut.len_pre,inf_eq_right.mpr (b.vLe s)]

theorem span_vol : (b.spanObj s).vol = s.val.width * b.mass := by
  have h := b.len_pre s ⊤
  rw [pre,Cut.pre_top,vHi,vLo,S.tie.len_view s b.fine_lo.good,
    S.tie.len_view s b.fine_hi.good] at h
  rw [mass,wt,mul_sub,h,add_sub_cancel_right]
  rfl

theorem pre_part (U) : b.pre s (b.part s U) = b.vLo s ⊔ b.vHi s ⊓ U := by
  rw [pre,part,Cut.pre_part,inf_eq_right.mpr (b.vLe s)]

variable {b} in
theorem Good.pre_view {X} (h : b.Good X) : b.pre s (b.view s X) = S.view s X :=
  Cut.pre_part_of_le _ _
    ((S.tie.view_le_view s b.fine_lo.good h.cut).mpr h.lo)
    ((S.tie.view_le_view s h.cut b.fine_hi.good).mpr h.hi)

variable {b} in
theorem Good.len_view {X} (h : b.Good X) :
    len (b.view s X) = s.val.width * b.wt X := by
  rw [wt,mul_sub,← S.tie.len_view s h.cut,← S.tie.len_view s b.fine_lo.good,
    ← h.pre_view s,b.len_pre]
  exact (add_sub_cancel_right ..).symm

@[simp] theorem view_lo : b.view s b.lo = ⊥ := by
  apply Cut.pre_injective
  rw [Cut.pre_bot,inf_eq_right.mpr (b.vLe s)]
  exact Cut.pre_part_of_le _ _ le_rfl (b.vLe s)

@[simp] theorem view_hi : b.view s b.hi = ⊤ := by
  apply Cut.pre_injective
  rw [Cut.pre_top]
  exact Cut.pre_part_of_le _ _ (b.vLe s) le_rfl

abbrev rLo (u) := (S.slot s).red u (b.vLo s)
abbrev rHi (u) := (S.slot s).red u (b.vHi s)

theorem rLe (u) : b.rLo s u ≤ b.rHi s u :=
  (S.slot s).red_mono u (b.vLe s)

abbrev spanLoc (u) := (b.rLo s u).interval (b.rHi s u) (b.rLe s u)

abbrev ind (u) : ((S.slot s).loc u).Lat → (b.spanLoc s u).Lat :=
  (b.rLo s u).intervalLat _ (b.rLe s u)

abbrev spanFace := (b.valid.plate s).toFace.interval (b.vLo s) (b.vHi s) (b.vLe s)

/-- Bundle at width `w` on this interval; horizontal charges use the prior history. -/
abbrev span (w : ℝ) :=
  (S.charged b.H s (b.a + w)).interval (b.vLo s) (b.vHi s) (b.vLe s)
    ((S.good_charged ..).mpr (b.fine_lo.good_view s))
    ((S.good_charged ..).mpr (b.fine_hi.good_view s))

theorem face_span (w) : (b.span s w).face = b.spanFace s := rfl
theorem span_mass (w) :
    (b.span s w).mass = (S.charged b.H s (b.a + w)).price (b.vHi s) -
      (S.charged b.H s (b.a + w)).price (b.vLo s) := Bundle.mass_interval ..

theorem span_mass_width (w w') :
    (b.span s w').mass = (b.span s w).mass + (w'-w) * (s.val.rate * (b.spanObj s).vol) := by
  rw [span_mass,span_mass,span_vol,mass,wt,vHi,vLo,
    S.price_view_width b.fine_hi.good s (b.fine_hi.good_view s) (b.a + w),
    S.price_view_width b.fine_lo.good s (b.fine_lo.good_view s) (b.a + w),
    ← s.val.rate_mul]
  ring

abbrev patch (t : S.menu) (f : (S.slot s).obj ⟶ₒ (S.slot t).obj) :
    b.spanObj s ⟶ₒ b.spanObj t :=
  f.patch (b.vLo s) (b.vHi s) (b.vLo t) (b.vHi t)

abbrev patchHot (t : S.menu) (u) (g : (S.slot s).loc u ⟶ₜ (S.slot t).loc u) :
    b.spanLoc s u ⟶ₜ b.spanLoc t u :=
  g.patch _ _ (b.rLe s u) _ _ (b.rLe t u)

theorem integral_patch {f : (S.slot s).obj ⟶ₒ (S.slot s).obj} {w w'}
    (hd : f.Stable (b.vLo s)) (hn : f.Stable (b.vHi s))
    (h : (S.charged b.H s (b.a + w)).Integral (S.charged b.H s (b.a + w')) f) :
    (b.span s w).Integral (b.span s w') (b.patch s s f) := by
  rw [patch,Hom.patch_eq hd hn]
  exact h.intervalMap ..

theorem integral_span_id {w w'} (h : w ≤ w') :
    (b.span s w).Integral (b.span s w') (b.spanObj s).id := by
  have k := b.integral_patch s (w := w) (w' := w') (f := (S.slot s).obj.id)
    (by simp [Hom.Stable]) (by simp [Hom.Stable])
    ((b.valid.plate s).integral_id (add_le_add_right h _))
  rwa [patch,Hom.patch_id] at k

theorem fee_span_id (w w') :
    (b.span s w).Fee (b.span s w') (b.spanObj s).id
      (max (w-w') 0 * (s.val.rate * (b.spanObj s).vol)) := by
  rcases le_total w w' with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), zero_mul]
    exact b.integral_span_id s h
  · have k := Bundle.Fee.inverse (g := (b.spanObj s).id) (b.integral_span_id s h)
      (fun _ => rfl) (fun _ => rfl)
    rw [b.span_mass_width s w',add_sub_cancel_left,zero_add] at k
    rwa [max_eq_left (sub_nonneg.mpr h)]

theorem sync_patch (t : S.menu) (w w' u)
    {f : (S.slot s).obj ⟶ₒ (S.slot t).obj} {g : (S.slot s).loc u ⟶ₜ (S.slot t).loc u}
    (hd : f.map (b.vLo s) ≤ b.vLo t) (hn : f.map (b.vHi s) ≤ b.vHi t)
    (h : (S.charged b.H s (b.a + w)).Sync (S.charged b.H t (b.a + w')) f u g) :
    (b.span s w).Sync (b.span t w') (b.patch s t f) u (b.patchHot s t u g) := by
  have gd : g.Carries (b.rLo s u) (b.rLo t u) := h.carries hd
  have gn : g.Carries (b.rHi s u) (b.rHi t u) := h.carries hn
  rw [patch,Hom.patch_eq hd hn,patchHot,Tower.Hom.patch_eq _ _ gd gn]
  exact h.intervalMap _ _ _ _ _ _ _ _ _ _ hd hn

end OAI.NumberTheory.ShaFiniteness.FS.Bin
