module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Actual
public import OAI.NumberTheory.Langlands.LatticeModifications.Agency
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.Drives

/-!
# Installing the single thermal slit
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open Lab Bays

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
variable {m : Micro} {B : ℝ} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {h : Chassis c}

open EN

namespace Press

variable {ι : Type} [Fintype ι] {I : Lab K} {L : Option ι → Lab K}
  (M : Press I L)
  {G : Geo K}

def board (u : ℝ) (x : State G (pack L)) (z : State G M.rest) : State G M.out :=
  (warm x (M.workCoeff*u) ⊗ₑ anchor G M.pad (M.padCoeff*u)) ⊗ₑ z

abbrev base (G : Geo K) (u : ℝ) := M.board (G:=G) u 0 0

lemma board_dist_sq (u : ℝ) (x y : State G (pack L)) (z w : State G M.rest) :
    dist (M.board u x z) (M.board u y w) ^ 2 = dist x y ^ 2 + dist z w ^ 2 := by
  rw [board,board,dist_tens_sq,dist_tens_tens_right,dist_warm]

lemma base_zero (G : Geo K) : M.base G 0 = 0 := by simp [base,board]

lemma line (u : ℝ) (x : State G (pack L)) (z : State G M.rest) :
    IsGeoLine (fun t => M.board (u*t) x z) := by
  intro s t
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [board,dist_tens_sq,dist_self,dist_anchor,dist_warm_warm_self,mul_pow,sq_abs]
  ring

def slit (G : Geo K) (u : ℝ) : Slit G M.out where
  line t := M.base G (u*t)
  geo := M.line _ _ _
  lo := u * M.lo
  hi := u * M.hi

def rotor (G : Geo K) (u : ℝ) : Rotor G M.out := [M.slit G u]

lemma step_board (u : ℝ) (x : State G (pack L)) (z : State G M.rest) :
    (M.slit G u).Step (M.board 0 x z) (M.board u x z) 1 := by
  refine ⟨_,M.line u x z,by rw [mul_zero], by rw [mul_one],
    dist (M.board 0 x z) (M.board 0 0 0),fun r => ?_⟩
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  simp only [slit,base,board_dist_sq,le_refl]

lemma ignite (G : Geo K) (u : ℝ) : (M.slit G u).Step 0 (M.base G u) 1 := by
  simpa only [← M.base_zero G] using M.step_board (G:=G) u 0 0

lemma mem_rotor {s : Slit G M.out} (u : ℝ) : s ∈ M.rotor G u ↔ s = M.slit G u :=
  List.mem_singleton

lemma lit (G : Geo K) (u : ℝ) : (M.rotor G u).Lit 0 := by
  intro s hs
  rw [(M.mem_rotor u).mp hs]
  exact (M.ignite G u).left

variable [BT.AptAPI.{0}] {v : Vocalist A p C}

/-- Any driven preparation. -/
def Fueled (v : Vocalist A p C) (f : M.Prep v.vox) : Prop :=
  (gen C).map f = (v.rep.fiber.gate M.gate).hom ≫ₐ (M.slit v.geo 1).clerk

lemma clerk (v : Vocalist A p C) (u : ℝ) :
    (M.rotor v.geo u).clerk = (M.slit v.geo u).clerk := by simp [rotor,Rotor.clerk]

private lemma scale_meter (hv : v.Valid) (u : ℝ) :
    (M.slit v.geo u).meter = (M.slit v.geo 1).meter.map (u * ·) (by fun_prop) := by
  apply ((M.slit _ u).marks hv).unique
  apply Meter.Drives.marks _ (draw_geo hv (M.slit _ u).geo)
  have d := ((M.slit _ 1).marks hv).drives.read_scale u ((M.slit _ 1).meter.read_map _ (by fun_prop))
  simpa only [slit,one_mul] using d

lemma scale_clerk (hv : v.Valid) {u : ℝ} (hu : 0 < u) :
    (M.slit v.geo u).clerk = (M.slit v.geo 1).clerk := by
  rw [Slit.clerk,Slit.clerk,M.scale_meter hv,Meter.proj_map _ _ measurableSet_Icc]
  apply congrArg
  ext
  simp [slit, mul_le_mul_iff_right₀ hu]

lemma exists_fueled (hv : v.Valid) : ∃ f, M.Fueled v f := by
  obtain ⟨g,hg⟩ := Rotor.exists_lens hv (M.lit _ 1)
  exact ⟨(v.rep.gate M.gate).hom ≫ₐ g, by rw [Fueled,AF.map_seq,hg,clerk]; rfl⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma unburn (hv : v.Valid) {f : M.Prep v.vox} (hf : M.Fueled v f)
    {u : ℝ} (hu : 0 < u) :
    ∃ g, (gen C).map g = (M.slit v.geo u).clerk ∧ f = (v.rep.gate M.gate).hom ≫ₐ g := by
  refine ⟨(v.rep.gate M.gate).inv ≫ₐ f, ?_, by simp⟩
  rw [AF.map_seq,hf,M.scale_clerk hv hu]
  change (v.rep.fiber.gate M.gate).inv ≫ₐ _ = _
  simp

section
variable [TensorMeasured (FG C)]

private abbrev Drives (v : Vocalist A p C) {J : Lab K} (r : Dial.Reading v.rep.fiber J)
    (x : ℝ → State v.geo J) :=
  r.Drives (fun t => (v.vocal.draw (x t)).val)

private lemma plus (hv : v.Valid) {J K' : Lab K} {r : Dial.Reading v.rep.fiber J}
    {s : Dial.Reading v.rep.fiber K'} {x y} (hr : Drives v r x) (hs : Drives v s y) :
    Drives v (Dial.plus _ r s) (fun t => x t ⊗ₑ y t) := by
  simp only [Drives,hv.vocal.tens]
  exact (hr.tensorAdd hs).via_iso _

private lemma temp {T} (hT : v.Marks T) (J : Lab K) (s : ℝ) :
    Drives v (Dial.temp _ T J s) (fun t => anchor v.geo J (s*t)) :=
  (hT J).drives.read_scale s ((T.m J).read_map _ _)

private lemma dial_eq (hv : v.Valid) {T} (hT : v.Marks T) :
    (M.slit v.geo 1).meter = M.dial T := by
  apply ((M.slit _ 1).marks hv).unique
  apply Meter.Drives.marks _ (draw_geo hv (M.slit _ 1).geo)
  simp only [slit,one_mul]
  exact plus hv (plus hv (temp hT _ _) (temp hT _ _)) (Meter.drives_const _)

lemma fueled (hv : v.Valid) {f} (hf : v.Fires M f) : M.Fueled v f := by
  obtain ⟨T,g,e⟩ := hf
  rw [Fueled,e,fire,Slit.clerk,M.dial_eq hv g]
  simp only [slit,one_mul,keep]

end
end Press
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
