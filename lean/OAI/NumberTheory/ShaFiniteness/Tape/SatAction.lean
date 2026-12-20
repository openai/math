module

public import OAI.NumberTheory.ShaFiniteness.Tape.Generic

/-!
# Saturation II: action of vertical operators

We use that sending a module forward by an operator (with a width shift) computes
the operator's image on the generic cut. This also gives a comap identity on saturation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness
open Stage.Obj OAI.NumberTheory.HeckeWeil.AR
variable {D : Script} {S : Square D}

namespace Square

variable (S)

/-- Image module, with a cost allowance `c`. -/
def forward (f : D.R) (c : ℝ) (T : S.Sections) : S.Sections :=
  fun w => (S.send f (w-c) w).map (T (w-c))

/-- Inverse-image module, with a cost allowance `c`. -/
def backward (f : D.R) (c : ℝ) (T : S.Sections) : S.Sections :=
  fun w => (S.send f w (w+c)).comap (T (w+c))

theorem forward_le_iff (f c) (T U) :
    S.forward f c T ≤ U ↔ ∀ w, (S.send f w (w+c)).map (T w) ≤ U (w+c) := by
  constructor
  · intro h w
    specialize h (w+c)
    rwa [forward, add_sub_cancel_right] at h
  · intro h w
    specialize h (w-c)
    rwa [sub_add_cancel] at h

theorem forward_gc (f c) (T U) :
    S.forward f c T ≤ U ↔ T ≤ S.backward f c U := by
  rw [S.forward_le_iff]
  exact forall_congr' fun _ => Hom.gc ..

variable {S} {T : S.Sections} {f : D.R} {c : ℝ}

theorem Neutral.forward (h : S.Neutral T) (hf : f.Good D.n) (hc : f.cost D.n ≤ c) :
    S.Neutral (S.forward f c T) :=
  fun _ => (S.neutral _).map (S.neutral _) (S.send_integral hf (by linarith)) (h _)

theorem Neutral.backward (h : S.Neutral T) (hf : f.Good D.n) (hc : f.cost D.n ≤ c) :
    S.Neutral (S.backward f c T) :=
  fun _ => (S.neutral _).comap (S.neutral _) (S.send_integral hf (by linarith)) (h _)

theorem Module.forward (h : S.Module T) (hf : f.Good D.n) (hc : f.cost D.n ≤ c) :
    S.Module (S.forward f c T) := by
  intro g hg hsc v w hw
  have h' : v-c + g.cost D.n ≤ w-c := by linarith
  unfold Square.forward
  rw [← Hom.comp_map, S.send_comm hg hf (hsc.commute _) hw (by linarith) (by linarith) h',
    Hom.comp_map]
  exact Hom.map_mono _ (h hg hsc h')

theorem Module.backward (h : S.Module T) (hf : f.Good D.n) (hc : f.cost D.n ≤ c) :
    S.Module (S.backward f c T) := by
  intro g hg hsc v w hw
  have h' : v+c + g.cost D.n ≤ w+c := by linarith
  unfold Square.backward
  rw [Hom.gc, ← Hom.comp_comap, S.send_comm hf hg (hsc.commute _).symm (by linarith) hw h'
    (by linarith), Hom.comp_comap]
  exact Hom.comap_mono _ ((Hom.gc ..).mp (h hg hsc h'))

end Square

namespace Tape
variable (t : Tape S) [t.Register]
variable {T U : S.Sections} {f : D.R} {c : ℝ}

theorem generic_prefix (h : S.Module T) (hc : 0 ≤ c) :
    t.generic (S.forward 1 c T) = t.generic T := by
  apply eq_of_len_eq
  · exact t.generic_mono fun _ => h.one (sub_le_self _ hc)
  · apply t.len_generic_of_slope
    have e : (fun w => len (S.forward 1 c T w)) = fun w => len (T (w-c)) :=
      funext fun _ => Hom.len_map_of_injective (S.send_one_inj (sub_le_self _ hc)) _
    rw [e]
    exact (t.slope_generic h).shift c

theorem generic_forward (h : S.Module T) (hf : f.Good D.n) (hc : f.cost D.n ≤ c) :
    t.generic (S.forward f c T) = (t.act f).map (t.generic T) := by
  have hn := hf.cost_nonneg.trans hc
  rw [← t.generic_prefix h hn]
  unfold generic
  rw [← t.take_act hf.rat]
  refine congrArg t.take (funext fun n => ?_)
  simp only [Square.evalLong, Square.forward]
  rw [← Hom.comp_map, S.ev_send _ hf (by linarith), Hom.comp_map]
  congr 1
  rw [← Hom.comp_map, S.ev_send_one _ (sub_le_self _ hn)]

theorem generic_map_le' (hf : f.Good D.n) (h : S.Module T) (hc : f.cost D.n ≤ c)
    (k : ∀ w, (S.send f w (w+c)).map (T w) ≤ U (w+c)) :
    (t.act f).map (t.generic T) ≤ t.generic U := by
  rw [← t.generic_forward h hf hc]
  exact t.generic_mono ((S.forward_le_iff ..).mpr k)

theorem sat_backward (hf : f.Good D.n) (hc : f.cost D.n ≤ c) (Y) :
    t.sat ((t.act f).comap Y) = S.backward f c (t.sat Y) := by
  apply le_antisymm
  · rw [← S.forward_gc]
    refine t.le_sat_of_neutral ((t.sat_module _).forward hf hc) ((t.neutral_sat _).forward hf hc) ?_
    rw [t.generic_forward (t.sat_module _) hf hc, Hom.gc]
    exact t.generic_sat_le' _
  · have hm := (t.sat_module Y).backward hf hc
    refine t.le_sat_of_neutral hm ((t.neutral_sat _).backward hf hc) ?_
    rw [← Hom.gc, ← t.generic_forward hm hf hc]
    exact (t.generic_mono ((S.forward_gc ..).mpr le_rfl)).trans (t.generic_sat_le' _)

theorem sat_act' (hf : f.Good D.n) {w w'} (hw : w + f.cost D.n ≤ w') (Y) :
    t.sat ((t.act f).comap Y) w = (S.send f w w').comap (t.sat Y w') := by
  rw [t.sat_backward hf (show _ ≤ w'-w by linarith), Square.backward, add_sub_cancel w w']

/-! ## Nonzero scalar action -/

theorem stable_generic_good (h : S.Module T) (hf : f.Good D.n) (hsc : f.Scalar) :
    t.Stable f (t.generic T) :=
  t.generic_map_le' hf h le_rfl (fun _ => h hf hsc le_rfl)

theorem stable_generic (h : S.Module T) (hf : f.Rat D.n) (hsc : f.Scalar) :
    t.Stable f (t.generic T) := by
  obtain ⟨x,hx,hg,hgf⟩ := id hf
  have ine : (Op.scalar x : D.R) ≠ 0 := Op.scalar_ne_zero hx
  have hgsc : (Op.scalar x : D.R).Scalar := ⟨_,rfl⟩
  have hinj := (t.act_scalar_bijective hg.rat hgsc ine).1
  have s := t.stable_generic_good h hgf (hgsc.mul hsc)
  rw [Stable, t.act_mul hg.rat hf, Hom.mul_map] at s
  have u := (t.act (Op.scalar x)).comap_mono (s.trans
    ((t.stable_generic_good h hg hgsc).hom.map_eq hinj).ge)
  rwa [Hom.comap_map_of_injective hinj, Hom.comap_map_of_injective hinj] at u

theorem stable_scalar' (hf : f.Rat D.n) (hsc : f.Scalar) {X} (hX : t.Adm X) :
    t.Stable f X := by
  refine closure_minimal ?_ (t.isClosed_stable f) hX
  intro Y hY
  rw [← t.generic_sat' hY]
  exact t.stable_generic (t.sat_module _) hf hsc

theorem comap_sat_scalar' (hf : f.Good D.n) (hsc : f.Scalar) (hne : f ≠ 0)
    {w w'} (hw : w + f.cost D.n ≤ w') (Y) :
    (S.send f w w').comap (t.sat Y w') = t.sat Y w := by
  refine le_antisymm ?_ ((Hom.gc ..).mp (t.sat_module Y hf hsc hw))
  rw [← t.sat_act' hf hw]
  refine t.le_sat_of_neutral (t.sat_module _) (t.neutral_sat _) ?_ w
  have hinj := (t.act_scalar_bijective hf.rat hsc hne).1
  rw [← (t.stable_generic_good (t.sat_module _) hf hsc).hom.map_eq hinj, Hom.gc]
  exact t.generic_sat_le' _

theorem map_sat_le' (hf : f.Good D.n) {w w'} (hw : w + f.cost D.n ≤ w') {X Y}
    (h : (t.act f).map X ≤ Y) :
    (S.send f w w').map (t.sat X w) ≤ t.sat Y w' := by
  rw [Hom.gc,← t.sat_act' hf hw]
  exact t.sat_mono ((Hom.gc ..).mp h) w

end Tape
end OAI.NumberTheory.ShaFiniteness
