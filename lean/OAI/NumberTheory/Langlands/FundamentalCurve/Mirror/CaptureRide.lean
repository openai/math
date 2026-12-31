module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Arm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Bloom

/-! Capture diminishing variance rides. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Spindle
open Code hiding Plane
open scoped Ac Space

set_option autoImplicit false

open Var
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C} {X : C} {s : Sheet S X}

variable [Measured C] [TensorMeasured C]
variable [LengthComplete C]
variable [SpaceTensor C] [Wired S]
variable [Phases] [Division] [TorsionData] [UnaryLaws]

open Filter
open Topology
variable {W : Bank N}


variable {I Λ : Type} {U : UFrame I} {x : I → C}
variable {r : Negative S x Λ} {τ : BaseToll Λ}

omit [Division] [TorsionData] [Phases] [UnaryLaws] in
private lemma leaf (p : HullLane → ℤ) (ht : ∀ l, (τ l).IsSymm) (l) :
    (deg (wordToll τ .leaf l) p : ℝ) = diag (dots (τ (l ()))) (way (stripLane p)) := by
  simp [deg,dotProduct,Matrix.mulVec,Fintype.sum_prod_type,Tree.pos,Tree.shape,Shape.pos,
    Fin.sum_univ_two,wordToll,diag,dots,form,way,stripLane,readout,(ht _).apply 0 1]
  ring

omit [Division] [TorsionData] [Phases] [UnaryLaws] in
private lemma cont (p) {c} (hc : 0 < c) :
    ∃ e > 0, ∀ a b : Triple, ‖a-b‖ < e → |diag b p - diag a p| < c := by
  have h : ContinuousAt (fun a => diag a p) 0 := by
    unfold diag form; fun_prop
  obtain ⟨e,he,k⟩ := Metric.continuousAt_iff.mp h c hc
  refine ⟨e,he,fun a b hb => ?_⟩
  have g := k (x:=b-a) (by rw [dist_zero_right,norm_sub_rev]; exact hb)
  rw [Real.dist_eq,show diag (b-a) p - diag 0 p = diag b p - diag a p by
    simp [diag,form]; ring] at g
  exact g


private lemma choose_plate (hr : Ride (catalog S W) U r τ) :
    ∃ d : ∀ j : I × ℕ, Plate W (r.tray j.1).s,
      ∀ p c, 0 < c → ∀ᶠ j in (U.prod UFrame.omega).f,
        Near ((d j).par p) (r.tray j.1).F.lo (r.tray j.1).F.hi
          (fun k => diag (r.dot τ j.1 k) (way p)) c := by
  obtain ⟨t,w,hw,hz,ht⟩ := hr
  choose a ha using hw
  refine ⟨fun j => a j.1 j.2, fun p c hc => (U.eventually_prod).mpr ?_⟩
  obtain ⟨e,he,g⟩ := cont (way p) (half_pos hc)
  filter_upwards [ht e he,(hz (way p)).eventually_lt_const (pow_pos hc 2)] with i hi wi
  obtain ⟨f,u,hf,hu,h⟩ := (ha i).2 p
  refine Eventually.filter_mono UFrame.omega_le_atTop ?_
  filter_upwards [Metric.tendsto_nhds.mp hf _ (half_pos hc),hu.eventually_lt_const wi]
    with n hn un
  refine ⟨_, (h n).mono un.le, fun k => abs_sub_le _ (diag (t i k) (way p)) _ |>.trans ?_⟩
  rw [dist_eq_norm] at hn
  exact (add_le_add ((norm_le_pi_norm _ k).trans hn.le)
    (g _ _ (hi k)).le).trans_eq (add_halves _)

variable [PhaseLaws] [TorsionLaws] [Random.API]
variable [Abel N] [Measured N] [SpaceTensor N]
variable [Degree.EnergyAPI.{0}] [SwayLaw] [MixtureLaw]


lemma capture_ride (hr : Ride (catalog S W) U r τ) (h : W.Deep)
    (b : Bloom S) (hc : Cloud U r τ) :
    ∃ (y : I × ℕ → C) (s : Negative S y Λ),
      IsCloud (U.prod UFrame.omega) s τ ∧ Targeted W (U.prod UFrame.omega) s τ := by
  obtain ⟨d,hd⟩ := choose_plate hr
  obtain ⟨_,_,hf⟩ := hc
  choose Z k hz hk sh pay using fun j => (d j).arm h (hf.valid _).pos hf.symm
  let s := r.pad Prod.fst Z
  refine ⟨_, s, b.pad U ⟨_,_,hf⟩ _ _ _ (U.prodFst _).tendsto hz,
    fun j => (d j).n,k,
    fun j => ⟨(d j).ne,hk j,fun _ => sh j _⟩, fun p c hp => ?_⟩
  filter_upwards [hd (stripLane p) c hp] with j hj
  unfold Skiff.Paid
  simp only [leaf p hf.symm]
  exact pay j (r.tray j.1).F p _ _ hj

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
