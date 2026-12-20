module

public import OAI.NumberTheory.ShaFiniteness.Initial.Fuse.Detect
public import OAI.NumberTheory.ShaFiniteness.Initial.Show
public import OAI.NumberTheory.ShaFiniteness.Tape.Section
public import OAI.NumberTheory.ShaFiniteness.FS.HotSend
public import OAI.NumberTheory.ShaFiniteness.FS.Full

/-!
Slot realization by evaluating saturated sections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Square
open Filter Topology OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open Stage Stage.Obj Tower WC WC.Bundle

variable {D : Script} {S : Square D} [TapeTheory]
variable {s : S.menu} {X Y : S.tape.Cut} {f : D.R}
variable {d w w' r : ℝ} {u : FinPlace D.K}

variable (S)

/-- The slot realization. -/
abbrev pic (s) (X) := S.scene (S.tape.sat X) s

private theorem forward_one {w w'} (hw : w ≤ w') (X) :
    (S.send 1 w w').map (S.tape.sat X w) ≤ S.tape.sat X w' :=
  S.tape.map_sat_le Op.good_one (D.wc_one hw) (by simp [S.tape.act_one])

/-- Images giving pictures or digits increase. -/
theorem mono_sat_image {V : S.W.C.Obj} (g : (w : ℝ) → (S.V w).obj ⟶ₒ V)
    (hg : ∀ {w w'}, w ≤ w' → (g w').comp (S.send 1 w w') = g w) (X) :
    Monotone (fun w => (g w).map (S.tape.sat X w)) := by
  intro w w' hw
  dsimp only
  rw [← hg hw, Hom.comp_map]
  exact (g w').map_mono (S.forward_one hw X)

theorem tendsto_pic (s X) :
    Tendsto (fun w => (S.ev s w).map (S.tape.sat X w)) atTop (𝓝 (S.pic s X)) :=
  tendsto_atTop_iSup (S.mono_sat_image _ (S.ev_send_one s) X)

theorem tendsto_digit (p d) (hx : S.tape.Small X) :
    Tendsto (fun w => (S.tape.digit p d w).map (S.tape.sat X w))
      atTop (𝓝 (S.tape.read p d X)) := by
  rw [S.tape.read_sat p d hx]
  exact tendsto_atTop_iSup (S.mono_sat_image _ (S.tape.digit_prefix p d) X)

theorem ev_le_pic (s w X) :
    (S.ev s w).map (S.tape.sat X w) ≤ S.pic s X :=
  le_iSup (fun w => (S.ev s w).map (S.tape.sat X w)) w

theorem substantial_pic (s w X) :
    ((S.slot s).can w).Substantial (S.pic s X) :=
  mem_closure_of_tendsto (S.tendsto_pic s X) (Eventually.of_forall fun w' => by
    have k := (S.integral_ev s w').rational.map (S.tape.neutral_sat X w').good
    exact ((S.slot s).good_can w).mpr (((S.slot s).good_can w').mp k))

theorem pic_mono (s) : Monotone (S.pic s) :=
  fun _ _ h => iSup_mono fun w => (S.ev s w).map_mono (S.tape.sat_mono h w)

theorem pic_bot (s) : S.pic s ⊥ = ⊥ := by simp [pic, scene]

theorem vert_pic (s) (hf : f.Good D.n) (h : (S.tape.act f).map X ≤ Y) :
    ((S.slot s).vert f).map (S.pic s X) ≤ S.pic s Y := by
  rw [pic, scene, Hom.map_iSup]
  refine iSup_le fun w => ?_
  rw [← Hom.comp_map, ← S.ev_send s hf le_rfl, Hom.comp_map]
  exact (Hom.map_mono _ (S.tape.map_sat_le hf le_rfl h)).trans (S.ev_le_pic ..)

theorem scalar_pic (s) (hf : f.Good D.n) (hs : f.Scalar) (hx : S.tape.Adm X) :
    ((S.slot s).vert f).Stable (S.pic s X) :=
  S.vert_pic s hf (S.tape.stable_scalar hf.rat hs hx)

theorem stable_pic (s) (hx : S.tape.Adm X) : (S.slot s).Stable (S.pic s X) := by
  intro q d
  have aux {r : ℝ} (hr : 0 ≤ r) :
      ((S.slot s).vert (D.pow q r)).map (S.pic s X) = S.pic s X :=
    eq_of_len_eq (S.scalar_pic s (D.good_pow q hr) (D.scalar_pow ..) hx)
      (Hom.len_map_of_injective ((S.slot s).vert_pow_bijective q r).1 _)
  rcases le_total 0 d with h|h
  · exact (aux h).le
  · calc
      ((S.slot s).vert (D.pow q d)).map (S.pic s X)
          = ((S.slot s).vert (D.pow q d)).map
              (((S.slot s).vert (D.pow q (-d))).map (S.pic s X)) := by
            rw [aux (neg_nonneg.mpr h)]
      _ ≤ S.pic s X := by
        rw [← Hom.mul_map, ← (S.slot s).vert_mul (D.rat_pow ..) (D.rat_pow ..),
          ← D.pow_add, add_neg_cancel, D.pow_zero, (S.slot s).vert_one, Hom.one_map]

end OAI.NumberTheory.ShaFiniteness.Square
