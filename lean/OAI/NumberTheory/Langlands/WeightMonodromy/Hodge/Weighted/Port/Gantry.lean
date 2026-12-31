module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Port.Counter
import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Tracks.SlotLane

/-!
# Low and high layouts in normalized panels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open Whirl Sight Sparse Restr Real Incidence

namespace Port

variable {p : ℕ} [Fact p.Prime] {K₀ K : GField} {ε δ L : ℝ} {m z : ℕ}
variable (P : Port p K₀ K ε δ L m)

/-- Lift from fine labels. -/
def lift (x : K.G) : AbsGal ℚ := (K.surjective_proj x).choose

lemma proj_lift (x : K.G) : K.proj (lift x) = x :=
  (K.surjective_proj x).choose_spec

lemma res_lift (x : K.G) : K₀.proj (lift x) = GField.res P.le x := by
  rw [← GField.res_proj P.le, proj_lift]

variable [EN.Env]

namespace Counter

variable {P} {Ω : Type} [Finite Ω] [Nonempty Ω] {rate : ℝ} (C : P.Counter Ω rate)

section Low

variable [LocalContactSum]

private theorem basin_layout (a : K₀.G) :
    ∃ M, Basin P.r C.D.diagram P.v P.site.x (T m) (exp (T m)) P.le le_rfl a M := by
  obtain ⟨_, h, _⟩ := P.buoy le_rfl a
  exact (C.works P.permit_m h).low a

@[no_expose]
def low (a : K₀.G) : Layout (C.slab P.W) (Sparse.Label P.le a) :=
  (C.basin_layout a).choose

lemma basin (a) :
    Basin P.r C.D.diagram P.v P.site.x (T m) (exp (T m)) P.le le_rfl a (C.low a) :=
  (C.basin_layout a).choose_spec

lemma low_defect (a) : (C.low a).defect (len (C.panel P.W).C) ≤ ε := by
  apply C.defect_le
  rw [C.len_broad]
  apply (C.basin a).defect.trans
  rw [P.width_eq, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left
    ((one_div_le_one_div_of_le P.permit_m.T_pos
      (le_self_pow₀ P.permit_m.T_one (by decide))).trans P.norm') P.permit_m.H_pos.le

def pier : Pier p Ω rate K₀ K ε where
  cabinet := C.cab
  S := C.room.S
  H := width P.site.x
  lens := C.room.lens
  jensen := C.room.jensen
  panel := C.panel
  sparse _ := C.sparse.focusAt_sparse _ _
  view := C.view
  W := P.W
  ge := P.W_ge
  lows := Sparse.Label P.le
  finite _ := inferInstance
  ne x := by
    obtain ⟨a, ha⟩ := GField.surjective_res P.le x
    exact ⟨⟨a,ha⟩⟩
  low := C.low
  defect := C.low_defect
  label _ j := lift j.val
  coarse _ j := (P.res_lift _).trans j.property

end Low

variable {a : K₀.G} (F : P.Fleet z a (width P.site.x)) (g : Gp p)

def high (w : PosReal) : Layout (C.slab w) F.batch :=
  (C.loc.slotLayout P.site (P.arm z (F.S g)) P.base (P.base + w)).map (F.e g).symm

variable [Sparse.PackingAPI]

lemma high_lane (w) :
    (C.view w).Lane (F.line.shift 0 (sail K g)) (C.high F g w) :=
  ((F.tracks g).lane C.room.plate P.ok.width.symm rfl
    (C.packs (F.buoy g) w) (C.len_eq w)).focusAt _ _

lemma high_defect (hz : Permit p L m z) {w : PosReal} (hw : tiny p z ≤ w.val) :
    (C.high F g w).defect (len (C.panel w).C) ≤ ε := by
  refine le_trans (C.defect_le _ ?_) P.norm'
  conv_rhs => rw [C.len_eq, P.width_eq]
  have h := F.buoy g
  refine ((C.packs h w).slot_defect h.contact).trans ?_
  let u := (P.arm z (F.S g)).highOrd (H m)
  calc
    100 * P.weight * H m * u * b p m z * exp (-y p z)
        = P.weight * H m * (100 * u * b p m z * exp (-y p z)) := by ring
    _ ≤ P.weight * H m * (w.val / T m) :=
      mul_le_mul_of_nonneg_left
        ((hz.feedback h.ordered).trans (div_le_div_of_nonneg_right hw hz.T_pos.le))
        (mul_nonneg P.weight_pos.le hz.H_pos.le)
    _ = _ := by ring

end Counter
end Port
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
