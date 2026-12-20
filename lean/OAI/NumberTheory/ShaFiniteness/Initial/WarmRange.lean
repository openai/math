module
public import OAI.NumberTheory.ShaFiniteness.Initial.WarmFlies

/-!
# Lagged lattice comparisons
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Tile
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

open OAI.NumberTheory.HeckeWeil.AR Topology

section

variable {H : Stage} [H.Strict] {M : H.Motion} {X : Tower M} {L K : X.Lat} {d : ℝ}

private theorem le_down (h : ∀ w, w < d → L ≤ K.down w) : L ≤ K.down d := by
  rw [← sup_eq_right]
  symm
  refine eq_of_len_eq le_sup_right (le_antisymm (len_mono le_sup_right) ?_)
  have c : Continuous (fun w => len (K.down w)) := by simp_rw [Tower.Lat.len_down]; fun_prop
  exact ge_of_tendsto (c.continuousWithinAt (s:=Set.Iio d) (x:=d))
    (eventually_nhdsWithin_of_forall (fun w hw => len_mono (sup_le (h w hw) (K.down_anti hw.le))))

theorem down_le (h : ∀ w, d < w → K.down w ≤ L) : K.down d ≤ L := by
  have a : K ≤ L.down (-d) := le_down fun w hw => by
    simpa only [Tower.Lat.down_down,neg_add_cancel,Tower.Lat.down_zero] using
      Tower.Lat.down_mono w (h (-w) (lt_neg.mpr hw))
  simpa only [Tower.Lat.down_down,neg_add_cancel,Tower.Lat.down_zero] using Tower.Lat.down_mono d a

end

open Play
variable {u : Port} {s : Stamp} (t : Tile u s) (v : FinPlace u.d.K)

def span (d : ℝ) :=
  (u.playY (lip s) v.1 .canon .canon (u.mint v.1 d)).range

def spanLat (d : ℝ) := (t.hot v).lat (span (s:=s) v d)

private theorem brief_width (w : ℝ) :
    RC.Brief ((u.z.Y (lip s) (std v.1) .canon).rollIm (u.z.G.res (std w))) := by
  rw [Scale.res_std]
  exact RC.brief_rollIm _ (HasSt.ofReal _ w).bdd

private theorem span_high {d : ℝ} (hd : 0 ≤ d) {w : ℝ} (hw : -s.lo v.1 (-d) < w) :
    (u.z.Y (lip s) (std v.1) .canon).rollIm (u.z.G.res (std w)) ≤ span v d :=
  u.mint_range_high s v.1 (.inl rfl) hd hw

private theorem brief_span {d : ℝ} (hd : 0 ≤ d) : RC.Brief (span (s:=s) v d) := by
  obtain ⟨w,hw⟩ := exists_gt (-s.lo v.1 (-d))
  exact (brief_width v w).mono (span_high v hd hw)

private theorem lat_width {w : ℝ} (hw : 0 ≤ w) :
    (t.hot v).lat ((u.z.Y (lip s) (std v.1) .canon).rollIm (u.z.G.res (std w))) =
      (t.base v).down w := by
  rw [Scale.res_std, ←t.hot_base]
  exact (t.hot v).base_down hw

variable {d : ℝ}

theorem span_lat_le (hd : 0 ≤ d) : t.spanLat v d ≤ t.base v := by
  rw [←t.hot_base]
  exact (t.hot v).lat_le_base (brief_span v hd)

theorem span_lat_low (hd : 0 ≤ d) :
    t.spanLat v d ≤ (t.base v).down (s.lo v.1 d) := by
  refine le_down fun w hw => ?_
  rcases le_total w 0 with h|h
  · exact (t.span_lat_le v hd).trans (by simpa using (t.base v).down_anti h)
  rw [←t.lat_width v h]
  exact (t.hot v).lat_le (brief_span v hd) (u.mint_range_low s v.1 (.inl rfl) hd hw)

theorem span_lat_high (hd : 0 ≤ d) :
    (t.base v).down (-s.lo v.1 (-d)) ≤ t.spanLat v d := by
  have h : s.lo v.1 (-d) ≤ 0 := sub_nonpos.mpr <|
    (min_le_left _ _).trans <| (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) s.pos.le).trans <|
    div_nonneg (mul_nonneg s.t_pos.le (prime_log_pos _).le) s.pos.le
  refine down_le fun w hw => ?_
  rw [←t.lat_width v ((neg_nonneg.mpr h).trans hw.le)]
  exact (t.hot v).lat_le (brief_width v w) (span_high v hd hw)

theorem warm_onto (hd : 0 ≤ d) :
    (t.warm v (u.mint v.1 d)).Onto (t.base v) (t.spanLat v d) := by
  rw [(t.agrees_can v (u.mint_rat _ _) (u.flies_mint _ _ _ hd)).eq, ←t.hot_base]
  exact (t.hot v).onto_base _ _ (brief_span v hd)

theorem warm_iso (hd : 0 ≤ d) :
    ∃ e : Tower.Iso (t.loc v) (t.loc v), e.hom = t.warm v (u.mint v.1 d) := by
  obtain ⟨e,h,-⟩ := (t.warm_onto v hd).iso rfl
  exact ⟨e,h⟩

theorem warm_agrees {T : u.d.Bop} (h : T.Rat) :
    t.Agrees v T (t.warm v T) := by
  obtain ⟨d,hd,c⟩ := u.flies_clear (lip s) v.1 h
  obtain ⟨e,he⟩ := t.warm_iso v hd
  have k := u.mint_rat v.1 d
  have p : t.Agrees v (u.mint v.1 d) e.hom := he.symm ▸
    (t.agrees_can v k (u.flies_mint _ _ _ hd)).warm
  exact (Agrees.div e p (t.agrees_sep v (k.mul h) c) k h).warm

theorem warm_mul {T U : u.d.Bop} (h : T.Rat) (k : U.Rat) :
    t.warm v (T*U) = t.warm v T * t.warm v U :=
  ((t.warm_agrees v h).mul (t.warm_agrees v k) h k).eq

end OAI.NumberTheory.ShaFiniteness.Init.Tile
