module

public import OAI.NumberTheory.ShaFiniteness.Tape.SatAction
public import OAI.NumberTheory.ShaFiniteness.Tape.LowAct

/-!
# Digit image of a module

An arbitrary module of sections (even non-neutral) has an image in each digit, by sampling
all widths. Its length is bounded by depth times generic rank, with equality for saturations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness
open Stage.Obj OAI.NumberTheory.HeckeWeil.AR Filter
variable {D : Script} {S : Square D} {T U : S.Sections}

namespace Square
variable (S) (q : Nat.Primes) (d : ℝ)

/-- Full digit image. -/
def sample (T : S.Sections) := ⨆ w, (S.low q d w).map (T w)

theorem low_le_sample (T w) : (S.low q d w).map (T w) ≤ S.sample q d T :=
  le_iSup (fun v => (S.low q d v).map (T v)) w

theorem le_sample (T) : T d ≤ S.sample q d T := by simpa using S.low_le_sample q d T d

theorem sample_mono : Monotone (S.sample q d) :=
  fun _ _ h => iSup_mono fun w => Hom.map_mono _ (h w)

theorem low_sample {e} (h : e ≤ d) (T) :
    (S.low q e d).map (S.sample q d T) = S.sample q e T := by
  simp only [sample,Hom.map_iSup,← Hom.comp_map,S.low_low q h]

theorem lowAct_sample {f : D.R} (hf : f.Good D.n) {c} (hc : f.cost D.n ≤ c)
    (h : ∀ w, (S.send f w (w+c)).map (T w) ≤ U (w+c)) :
    (S.lowAct q d f).map (S.sample q d T) ≤ S.sample q d U := by
  rw [sample,Hom.map_iSup]
  refine iSup_le fun w => ?_
  rw [← Hom.comp_map,← S.low_send q d hf (add_le_add_right hc w), Hom.comp_map]
  exact (Hom.map_mono _ (h w)).trans (S.low_le_sample ..)

variable {S}

theorem Module.stable_sample {f : D.R} (h : S.Module T) (hf : f.Good D.n) (hsc : f.Scalar) :
    (S.lowAct q d f).Stable (S.sample q d T) :=
  S.lowAct_sample q d hf le_rfl (fun _ => h hf hsc le_rfl)

theorem Neutral.sample (h : S.Neutral T) : (S.V d).Neutral (S.sample q d T) :=
  (S.neutral d).iSup fun w => (S.neutral w).map (S.neutral d) (S.low_integral q d w) (h w)

theorem Module.mono_low (h : S.Module T) :
    Monotone fun w => (S.low q d w).map (T w) := by
  intro v w hw
  dsimp only
  rw [← S.low_prefix q d hw,Hom.comp_map]
  exact Hom.map_mono _ (h.one hw)

variable {d}

variable (S)

theorem len_low (hd : 0 ≤ d) (T : S.Sections) {v w} (hw : v + d = w) :
    len ((S.low q d w).map (T w)) =
      len (T w) - len ((S.send (D.pow q d) v w).comap (T w)) := by
  rw [Hom.len_map,gap_eq,S.low_ker q hd,show w-d = v by linarith,inf_comm,
    ← Hom.map_comap,Hom.len_map_of_injective (S.send_pow_inj q hd hw.le)]

end Square

namespace Tape

variable (t : Tape S) [t.Register] (q : Nat.Primes) {d : ℝ}

theorem len_sample_le (hd : 0 ≤ d) (h : S.Module T) :
    len (S.sample q d T) ≤ d * len (t.generic T) := by
  refine rank_iSup_le (h.mono_low q d) (fun w => (t.slope_generic h).lower hd ?_)
  filter_upwards [eventually_ge_atTop w] with v hv
  rw [add_comm, ← le_sub_iff_add_le]
  refine (len_mono (h.mono_low q d (show w ≤ v+d by linarith))).trans ?_
  rw [S.len_low q hd T rfl]
  exact sub_le_sub_left (len_mono ((Hom.gc ..).mp (h.pow q hd le_rfl))) _

theorem len_low_sat (hd : 0 ≤ d) (X v) :
    len ((S.low q d (v+d)).map (t.sat X (v+d))) = len (t.sat X (v+d)) - len (t.sat X v) := by
  rw [S.len_low q hd _ rfl,t.comap_sat_scalar' (D.good_pow q hd) (D.scalar_pow ..)
    (D.pow_ne_zero q d) (D.wc_pow q hd le_rfl)]

theorem len_sample_sat (hd : 0 ≤ d) (X) :
    len (S.sample q d (t.sat X)) = d * len (t.generic (t.sat X)) := by
  refine (t.len_sample_le q hd (t.sat_module X)).antisymm
    ((t.slope_generic (t.sat_module X)).upper hd (.of_forall fun v => ?_))
  rw [add_comm (len _), ← sub_le_iff_le_add, ← t.len_low_sat q hd]
  exact len_mono (S.low_le_sample ..)

theorem lowAct_sample_sat (d) {f : D.R} (hf : f.Good D.n) {X Y}
    (h : (t.act f).map X ≤ Y) :
    (S.lowAct q d f).map (S.sample q d (t.sat X)) ≤ S.sample q d (t.sat Y) :=
  S.lowAct_sample q d hf le_rfl fun _ => t.map_sat_le' hf le_rfl h

omit [t.Register] in
theorem sample_sat_mono (d) : Monotone (fun X => S.sample q d (t.sat X)) :=
  (S.sample_mono q d).comp t.sat_mono

theorem len_sat_increment {a b} (h : a ≤ b) (X) :
    len (t.sat X b) ≤ len (t.sat X a) + (b - a) * len X := by
  obtain ⟨d,hd,rfl⟩ := exists_nonneg_add_of_le h
  let q : Nat.Primes := ⟨2,Nat.prime_two⟩
  rw [add_sub_cancel_left, add_comm (len _), ← sub_le_iff_le_add, ← t.len_low_sat q hd]
  refine (len_mono (S.low_le_sample ..)).trans ?_
  rw [t.len_sample_sat q hd]
  exact mul_le_mul_of_nonneg_left (len_mono (t.generic_sat_le' _)) hd

end Tape
end OAI.NumberTheory.ShaFiniteness
