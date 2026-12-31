module

public import OAI.NumberTheory.Langlands.Study.StudyWittBasic
public import OAI.ArithmeticGeometry.Langlands.AinfBrackets
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# Operations on regular Witt functions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Study

open ArithmeticGeometry ArithmeticGeometry.Langlands NumberTheory.Langlands

open Langlands.BLine Filter Topology

variable {p : ℕ} [Fact p.Prime]
local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
variable (S : Study (Tilt p (Cp p))) (V : Set (BLine (Tilt p (Cp p))))

variable {S V} {f g : Tilt p (Cp p) → AinfC p}

theorem regOn_of_pow {a : K → K} (hr : V ⊆ S.region)
    (h : S.RegOn V (a ^ p)) : S.RegOn V a := by
  intro x hx
  apply S.germ_root (hr hx)
  rw [ringExpChar.eq K p]; exact h x hx
  
theorem regOn_of_pow_iter {a : K → K} (hr : V ⊆ S.region) {i : ℕ}
    (h : S.RegOn V (a ^ p ^ i)) : S.RegOn V a := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ, pow_mul] at h
    exact ih (regOn_of_pow hr h)

theorem WRegOn.digit (hf : S.WRegOn V f) (hr : V ⊆ S.region) (i : ℕ) :
    S.RegOn V (fun z ↦ ((f z).digit i : K)) := by
  apply regOn_of_pow_iter hr (i := i)
  convert hf i using 1
  funext z
  rw [Pi.pow_apply]
  exact congrArg Subtype.val ((f z).digit_pow i)

theorem wRegOn_of_digit (h : ∀ i, S.RegOn V (fun z ↦ ((f z).digit i : K))) :
    S.WRegOn V f := by
  intro i
  convert (h i).pow (p^i) using 1
  funext z
  rw [← WittVector.digit_pow]
  rfl


theorem WRegOn.boxPhi (hf : S.WRegOn V f) (hr : V ⊆ S.region) (k : ℤ) :
    S.WRegOn V (fun z ↦ boxPhi p k (f z)) := by
  intro n
  induction k using Int.induction_on with
  | zero => simpa using hf n
  | succ k ih =>
    convert ih.pow p using 1
    funext z
    beta_reduce
    rw [add_comm _ 1, boxPhi_add_apply, boxPhi_eq p 1, zpow_one]
    rfl
  | pred k ih =>
    apply regOn_of_pow hr
    convert ih using 1
    funext z
    change (((Witt.frob (Langlands.boxPhi p _ (f z))).coeff n) : K) = _
    rw [← zpow_one Witt.frob, ← boxPhi_eq, ← boxPhi_add_apply, add_sub_cancel]

theorem WRegOn.div_pow_p (hf : S.WRegOn V f) (hr : V ⊆ S.region) (k : ℕ)
    (he : ∀ x ∈ V, ∀ᶠ z in x.cn, f z = (p : A)^k * g z) : S.WRegOn V g := by
  apply wRegOn_of_digit
  intro i
  refine (hf.digit hr (i+k)).congr hr ?_
  intro x hx
  filter_upwards [he x hx] with z hz
  rw [hz, mul_comm, WittVector.digit_mul_pow_add]
  
private theorem divGlobal (hf : S.WRegOn V f) {w : K → A}
    (hw : S.WRegOn V w) (hr : V ⊆ S.region) {c : ℝ}
    (hc : 0 < c) (h : ∀ z, c ≤ ‖((w z).coeff 0 : K)‖)
    (eq : ∀ x ∈ V, ∀ᶠ z in x.cn, f z = w z * g z) :
    S.WRegOn V g := by
  let R := S.reg V
  let wf : WittVector p R := WittVector.mk p (fun i ↦ ⟨_,hf i⟩)
  let ww : WittVector p R := WittVector.mk p (fun i ↦ ⟨_,hw i⟩)
  let b : R := ⟨fun z ↦ ((w z).coeff 0 : K)⁻¹, fun x hx ↦
    S.germ_inv (hr hx) (hw 0 x hx) c hc (Eventually.of_forall h)⟩
  let u := Units.mkOfMulEqOne (ww.coeff 0) b (by
    apply Subtype.ext; funext z
    exact mul_inv_cancel₀ (norm_pos_iff.mp (hc.trans_le (h z))))
  let : CharP R p := charP_of_injective_algebraMap (algebraMap K _).injective p
  let e : (WittVector p R)ˣ := WittVector.mkUnit (show ww.coeff 0 = u from rfl)
  let wg := (↑e⁻¹ : WittVector p R) * wf
  intro i
  have hi : S.RegOn V (wg.coeff i).val := (wg.coeff i).property
  refine hi.congr hr ?_
  intro x hx
  filter_upwards [eq x hx] with z hz
  let ev : WittVector p R →+* WittVector p K :=
    WittVector.map ((Pi.evalRingHom _ z).comp R.val.toRingHom)
  let incl : A →+* WittVector p K := WittVector.map (unitBall K).subtype
  have hvf : ev wf = incl (f z) := by ext; rfl
  have hvw : ev e = incl (w z) := by ext; rfl
  have he : ev wg = incl (g z) := by
    simp only [wg,map_mul,hvf,hz]
    rw [← hvw, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  exact congrArg (·.coeff i) he

theorem WRegOn.div (hf : S.WRegOn V f) {w : K → A}
    (hw : S.WRegOn V w) (hr : V ⊆ S.region)
    (h : ∀ x ∈ V, ∃ c : ℝ, 0 < c ∧ ∀ᶠ z in x.cn, c ≤ ‖(w z).coeff 0‖)
    (eq : ∀ x ∈ V, ∀ᶠ z in x.cn, f z = w z * g z) :
    S.WRegOn V g := by
  intro i x hx
  obtain ⟨c,hc,h⟩ := h x hx
  let w' (z : K) := if c ≤ ‖(w z).coeff 0‖ then w z else 1
  have e : w =ᶠ[x.cn] w' := h.mono (fun z hz ↦ (ite_eq_left hz).symm)
  have hs := Set.singleton_subset_iff.mpr hx
  have hw' : S.WRegOn {x} w' :=
    (hw.mono hs).congr (hs.trans hr) (by simpa)
  refine divGlobal (g := g) (hf.mono hs) hw' (hs.trans hr) (lt_min hc zero_lt_one) ?_ ?_
    i x (Set.mem_singleton _)
  · intro z
    change _ ≤ ‖(w' z).coeff 0‖
    unfold w'
    split
    · exact le_trans (min_le_left ..) ‹_›
    · simp
  · rintro _ rfl
    filter_upwards [eq _ hx,e] with z hz hw
    rwa [← hw]

theorem WRegOn.div_boxBracket (hf : S.WRegOn V f) (hr : V ⊆ S.region) (d : ℚ)
    (eq : ∀ x ∈ V, ∀ᶠ z in x.cn, f z = boxBracket p d * g z) :
    S.WRegOn V g := by
  refine hf.div (wRegOn_const (boxBracket p d)) hr ?_ eq
  intro x _
  refine ⟨_,?_,Eventually.of_forall (fun _ ↦ le_refl _)⟩
  rw [boxBracket_eq,WittVector.teichmuller_coeff_zero]
  change 0 < ‖Tilt.scale _ _‖
  rw [Tilt.norm_scale]
  exact pRad_pos p _

end OAI.NumberTheory.Langlands.Study
