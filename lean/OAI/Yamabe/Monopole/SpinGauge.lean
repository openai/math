module
public import OAI.Yamabe.Monopole.GaugeGroup
public import OAI.Yamabe.Monopole.SpinSmooth

namespace OAI

public section
noncomputable section
namespace Yamabe.Monopole
open Yamabe.Manifolds Function FiniteQuotient

namespace SpinGaugeGroup

instance : Space SpinGaugeGroup := space proj0_cover.isLocalHomeomorph
instance : Unparameterized SpinGaugeGroup := plain _
theorem proj0_smoothCover : SmoothCover proj0 := smoothCover _ proj0_surjective
instance : SmoothGroup SpinGaugeGroup := proj0_smoothCover.smoothGroup

@[expose] def proj : Spin4 × GaugeGroup →G SpinGaugeGroup := ⟨proj0, proj0_smoothCover.smooth⟩

theorem proj_eq_one (x : Spin4 × GaugeGroup) : proj x = 1 ↔ x = 1 ∨ x = (-1, GaugeGroup.z) :=
  proj0_eq_one x

theorem proj_surjective : Surjective proj := proj0_surjective
theorem proj_cover : IsCoveringMap proj := proj0_cover
theorem proj_smoothCover : SmoothCover proj := proj0_smoothCover
theorem metric_proj : IsMetricQuotient proj := metric_proj0

@[elab_as_elim]
theorem ind {motive : SpinGaugeGroup → Prop} (y : SpinGaugeGroup) (proj : ∀ x, motive (proj x)) :
    motive y := ind0 y proj

section
variable {T : Type*} [Group T] [TopologicalSpace T] [Space T] (f : Spin4 × GaugeGroup →G T)
  (h : f (-1, GaugeGroup.z) = 1)

def lift : SpinGaugeGroup →G T :=
  ⟨lift0 f.toMonoidHom h, proj0_smoothCover.descend <| by simpa using f.smooth⟩

@[simp] theorem lift_proj (x : Spin4 × GaugeGroup) : lift f h (proj x) = f x :=
  lift0_proj0 f.toMonoidHom h x
end

@[simp] theorem proj_kernel : proj (-1, GaugeGroup.z) = 1 := (proj_eq_one _).mpr (.inr rfl)

def spin : Spin4 →G SpinGaugeGroup := proj.comp (SmoothGroupHom.inl _ _)
def gauge : GaugeGroup →G SpinGaugeGroup := proj.comp (SmoothGroupHom.inr _ _)

@[simp] theorem proj_inl (s : Spin4) : proj (s,1) = spin s := by rfl
@[simp] theorem proj_inr (g : GaugeGroup) : proj (1,g) = gauge g := by rfl

theorem spin_mul_gauge (s : Spin4) (g : GaugeGroup) : spin s * gauge g = proj (s,g) := by
  rw [← proj_inl, ← proj_inr, ← map_mul]
  simp
theorem gauge_mul_spin (g : GaugeGroup) (s : Spin4) : gauge g * spin s = proj (s,g) := by
  rw [← proj_inl, ← proj_inr, ← map_mul]
  simp

theorem commute (s : Spin4) (g : GaugeGroup) : Commute (spin s) (gauge g) :=
  (spin_mul_gauge ..).trans (gauge_mul_spin ..).symm

@[simp] theorem spin_neg_one : spin (-1) = gauge GaugeGroup.z := by
  have h : spin (-1) * gauge GaugeGroup.z = 1 := (spin_mul_gauge ..).trans proj_kernel
  simpa [← map_inv] using (mul_eq_one_iff_eq_inv.mp h)

theorem spin_injective : Injective spin := by
  rw [injective_iff_map_eq_one]
  intro s h
  rcases (proj_eq_one (s,1)).mp h with h|h
  · exact congrArg Prod.fst h
  · exact (GaugeGroup.z_ne_one (congrArg Prod.snd h.symm)).elim

theorem gauge_injective : Injective gauge := by
  rw [injective_iff_map_eq_one]
  intro g h
  rcases (proj_eq_one (1,g)).mp h with h|h
  · exact congrArg Prod.snd h
  · exact (minus (congrArg Prod.fst h.symm)).elim

def rot : SpinGaugeGroup →G SO4 := lift (Spin4.rot.comp (SmoothGroupHom.fst _ _)) (by simp)
def adj : SpinGaugeGroup →G AdjointGaugeGroup :=
    lift (AdjointGaugeGroup.proj.comp (SmoothGroupHom.snd _ _)) (by simp)

@[simp] theorem rot_proj (x : Spin4 × GaugeGroup) : rot (proj x) = Spin4.rot x.1 := lift_proj _ _ _
@[simp] theorem adj_proj (x : Spin4 × GaugeGroup) : adj (proj x) = AdjointGaugeGroup.proj x.2 := lift_proj _ _ _
@[simp] theorem rot_spin (s : Spin4) : rot (spin s) = Spin4.rot s := rot_proj (s,1)
@[simp] theorem rot_gauge (g : GaugeGroup) : rot (gauge g) = 1 := (rot_proj (1,g)).trans (map_one _)
@[simp] theorem adj_spin (s : Spin4) : adj (spin s) = 1 := (adj_proj (s,1)).trans (map_one _)
@[simp] theorem adj_gauge (g : GaugeGroup) : adj (gauge g) = AdjointGaugeGroup.proj g := adj_proj (1,g)

theorem gauge_conj (x : SpinGaugeGroup) (g : GaugeGroup) :
    gauge (AdjointGaugeGroup.conj (adj x) g) = x * gauge g * x⁻¹ := by
  induction x using ind with | proj x =>
    rw [adj_proj, AdjointGaugeGroup.conj_proj, ← proj_inr, ← proj_inr, ← map_inv,
      ← map_mul, ← map_mul]
    exact congrArg proj (Prod.ext (by simp) (by simp))

theorem commute_circle (x : SpinGaugeGroup) (c : Circle) : Commute x
    (gauge (GaugeGroup.circle c)) := by
  induction x using ind with | proj x =>
    rw [← Prod.eta x, ← spin_mul_gauge]
    exact (commute ..).mul_left ((GaugeGroup.commute_circle _ _).map gauge)

theorem commute_z (x : SpinGaugeGroup) : Commute x (gauge GaugeGroup.z) := by
  induction x using ind with | proj x =>
    rw [← Prod.eta x, ← spin_mul_gauge]
    exact (commute ..).mul_left ((GaugeGroup.commute_z _).map gauge)

theorem commute_triFlip (x : SpinGaugeGroup) : Commute x (gauge GaugeGroup.triFlip) := by
  rw [GaugeGroup.triFlip, map_mul]
  exact (commute_z _).mul_right (commute_circle ..)

/-- The diagonal lift used in the splitting over SO(4), with optional conjugation. -/
def diagonal (u : CoveringGaugeGroup) : Spin4 →G CoveringGaugeGroup where
  toFun s := u * CoveringGaugeGroup.mk (fun _ => s.1) 1 * u⁻¹
  map_one' := by simp [CoveringGaugeGroup.mk_one]
  map_mul' a b := by
    have : CoveringGaugeGroup.mk (fun _ => (a*b).1) 1 =
        CoveringGaugeGroup.mk (fun _ => a.1) 1 * CoveringGaugeGroup.mk (fun _ => b.1) 1 := by
      apply CoveringGaugeGroup.ext <;> simp
    rw [this]; simp [mul_assoc]
  smooth' := by
    have hh : Smooth ⊤ (fun s : Spin4 => CoveringGaugeGroup.mk (fun _ => s.1) 1) :=
      CoveringGaugeGroup.smooth_iff.mpr ⟨fun _ => smooth_fst, smooth_const⟩
    exact (smooth_const.gmul hh).gmul smooth_const

theorem diagonal_apply (u : CoveringGaugeGroup) (s : Spin4) :
    diagonal u s = u * CoveringGaugeGroup.mk (fun _ => s.1) 1 * u⁻¹ := by rfl

@[simp] theorem diagonal_one (s : Spin4) :
    diagonal 1 s = CoveringGaugeGroup.mk (fun _ => s.1) 1 := by simp [diagonal_apply]

@[simp] theorem diagonal_neg_one (u : CoveringGaugeGroup) : diagonal u (-1) = GaugeGroup.zLift := by
  change u * GaugeGroup.zLift * u⁻¹ = _
  rw [← GaugeGroup.sign_zLift.commute, mul_inv_cancel_right]

def splitWith (u : CoveringGaugeGroup) : SO4 →G SpinGaugeGroup :=
  Spin4.lift (proj.comp ((SmoothGroupHom.id _).prod (GaugeGroup.proj.comp (diagonal u)))) (by simp)

@[simp] theorem splitWith_rot (u : CoveringGaugeGroup) (s : Spin4) :
    splitWith u (Spin4.rot s) = proj (s, GaugeGroup.proj (diagonal u s)) := by
  simp [splitWith]

@[simp] theorem rot_splitWith (u : CoveringGaugeGroup) (r : SO4) :
    rot (splitWith u r) = r := by
  obtain ⟨_, rfl⟩ := Spin4.surjective_rot r
  simp

def split : SO4 →G SpinGaugeGroup := splitWith 1

@[simp] theorem splitWith_one : splitWith 1 = split := by rfl

@[simp] theorem split_rot (s : Spin4) :
    split (Spin4.rot s) = proj (s, GaugeGroup.proj (CoveringGaugeGroup.mk (fun _ => s.1) 1)) := by
  rw [← splitWith_one, splitWith_rot, diagonal_one]

@[simp] theorem rot_split (r : SO4) : rot (split r) = r := rot_splitWith 1 r

private theorem vertExists (x : SpinGaugeGroup) :
    ∃ g, gauge g = x * (split (rot x))⁻¹ := by
  induction x using ind with | proj x =>
    refine ⟨x.2 * (GaugeGroup.proj (diagonal 1 x.1))⁻¹, ?_⟩
    rw [rot_proj, ← splitWith_one, splitWith_rot, ← map_inv proj, ← map_mul, ← proj_inr]
    exact congrArg proj (Prod.ext (by simp) (by simp))

def vert (x : SpinGaugeGroup) : GaugeGroup := (vertExists x).choose

theorem gauge_vert (x : SpinGaugeGroup) : gauge (vert x) = x * (split (rot x))⁻¹ :=
  (vertExists x).choose_spec

theorem vert_proj (x : Spin4 × GaugeGroup) :
    vert (proj x) = x.2 * (GaugeGroup.proj (diagonal 1 x.1))⁻¹ := by
  apply gauge_injective
  rw [gauge_vert, rot_proj, ← splitWith_one, splitWith_rot, ← map_inv proj, ← map_mul, ← proj_inr]
  exact congrArg proj (Prod.ext (by simp) (by simp))

@[simp] theorem vert_gauge (g : GaugeGroup) : vert (gauge g) = g :=
  gauge_injective (by simp [gauge_vert])

@[simp] theorem vert_split (r : SO4) : vert (split r) = 1 :=
  gauge_injective (by simp [gauge_vert])

@[simp] theorem vert_one : vert 1 = 1 :=
  gauge_injective (by simp [gauge_vert])

@[simp] theorem vert_gauge_mul (g : GaugeGroup) (x : SpinGaugeGroup) : vert (gauge g * x) = g * vert x :=
  gauge_injective (by simp [gauge_vert, mul_assoc])

theorem gauge_vert_of_rot_eq_one {x : SpinGaugeGroup} (h : rot x = 1) : gauge (vert x) = x := by
  simp [gauge_vert, h]

theorem smooth_vert : Smooth ⊤ vert := by
  apply proj_smoothCover.descend
  simp only [vert_proj]
  exact smooth_snd.gmul (GaugeGroup.proj.smooth.comp ((diagonal 1).smooth.comp smooth_fst)).ginv

abbrev rotRep : SpinGaugeGroup →G (E4 ≃L[ℝ] E4) := SO4.gl.comp rot

end SpinGaugeGroup

end Yamabe.Monopole

end

end

end OAI
