module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Costume.Dress
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Studio.Retail
import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Play.Lights

/-!
# Installing the tag thermometer through marker-compatible tapes
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands EN Lab Digit

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Costume

open Studio Play Pricing Fits

variable {p : ℕ} [Fact p.Prime]
variable {L : Type} [NontriviallyNormedField L]
variable {I : Type} [DecidableEq I]

def hue (c h : I) (i : Cells I L) : Shade := if i.1 = c then 0 else if i.1 = h then 2 else 1

private lemma mid {c h : I} (hne : c ≠ h) (t : ℝ) {n : ℕ} :
    (tagTrack (hue (L:=L) c h) t : Track _ n) =
    (1 / 2:ℝ) • (lights (·.1 ≠ c) t + lights (·.1 = h) t) := by
  funext i j u
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, tagTrack, hue, lights, ne_eq, ite_not]
  split_ifs with hc hh hh
  · exact (hne (hc.symm.trans hh)).elim
  all_goals norm_num [Pricing.sign] <;> ring

variable [Fintype I] {c h : I}

lemma signs (hne : c ≠ h) :
    (∑ i, Pricing.sign (hue (L:=L) c h i) ^ 2) = 2 * absDegree L := by
  have e (i : Cells I L) : Pricing.sign (hue c h i) ^ 2 =
      (if i.1 = c then 1 else 0) + (if i.1 = h then 1 else 0) := by
    unfold hue
    split_ifs with hc hh
    · exact (hne (hc.symm.trans hh)).elim
    all_goals norm_num [Pricing.sign]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp [e, Finset.sum_add_distrib, two_mul, Q]

variable [LocalFld L] [IsUltrametricDist L] [NormedAlgebra ℚ_[p] L]
variable {e v : Tape I L} {l : Marker I L}

def spliceGate (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (e : Tape I L) (b : ℕ) :
    Wire p (Cells I L) b (I → Word L b) :=
  gate (wire p e b).toEquiv

omit [DecidableEq I] in
private lemma lightsUp (f : Fits (v.trans e) l c h) (b) :
    LightsUp (·.1 ≠ c) (spliceGate p e b) (dress p v) (l.tag b).S ∧
    LightsUp (·.1 = h) (spliceGate p e b) (dress p v) (l.tag b).T := by
  constructor <;> intro x y
  all_goals
    change wire p e b (rotation p v b x) - wire p e b (rotation p v b y) ∈ _ ↔ _
    rw [wire_rotation, wire_rotation, ←map_sub]
    change zip b (v.trans e) (zip0 p L b (x - y)) ∈ _ ↔ _
  · rw [f.mem_S]
    simp only [zip0_eq_zero, Pi.sub_apply, sub_eq_zero, Prod.forall]
    exact ⟨fun a i k hc => a i hc k, fun a i hc k => a i k hc⟩
  · rw [f.mem_T, zip0_eq_zero]
    simp only [Pi.sub_apply, sub_eq_zero, Prod.forall]
    exact ⟨fun a i k e => e ▸ a k, fun a k => a h k rfl⟩

variable {G : Geo finiteKit} (m : Player p G) [API]

lemma denominator (b M : ℕ) :
    Marker.Tag.denominator G (Word L b) M = rawDen p (b * M) m.w (absDegree L) := by
  let A := Fin M → Vec p b (Q L)
  have e : G.rate (ofFinite A) = m.w * (physical p A).mass :=
    (m.valid.laws (.ofFinite A)).rate
  let v : Gate (ofFinite A) (ofFinite (Fin M → Word L b)) :=
    gate (Equiv.piCongrRight fun _ => (unspool p L b).toEquiv)
  rw [Marker.Tag.denominator, rawDen, ←rate_gate G v, e, mass_physical]
  congr 1
  simp [A, Vec, Q, C, Real.log_pow, logP]
  ring

lemma read (f : Fits (v.trans e) l c h) (hne : c ≠ h) (b M : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    m.pads (spliceGate p e b) (dress p v) (tagTrack (hue c h)
      (r / rawDen p (b * M) m.w (absDegree L))) = (l.tag b).amp G M r := by
  rw [Marker.Tag.amp, denominator m]
  exact m.pads_thermo _ _ _ _ (div_nonneg hr (Real.sqrt_nonneg _))
    (lightsUp f b).1 (lightsUp f b).2 _ (mid hne _)

open LinearAlgebra.Langlands.MatrixTape LinearAlgebra.Langlands.MatrixTape Matrix
variable {ι : Type} [Fintype ι] {d : ι → ℕ} [DecidableEq (Shape d)]

theorem wired {f : Frame p d L} (basic : f.Basic)
    {W : Type} {t : Mask (Shape d) L} {w : Shape d → W} {sharp : Bool}
    (hmask : t.Valid (hidden f) (shown f) sharp w)
    (v : Gp p → Tape (Shape d) L) (cont : ∀ x, Continuous (fun g => v g x))
    (hv : ∀ g, ∃ a : L, ‖a‖=1 ∧ ∀ x,
      t.full.val *ᵥ v g x = a • left (f.rho g) (t.full.val *ᵥ x)) :
    Wired f (hue t.cold t.hot) (fun g => dress p (v g)) (absDegree L) := by
  have ne : t.cold ≠ t.hot := fun e => (show true ≠ false by decide) <|
    hmask.negative.symm.trans ((congrArg t.palette e).trans hmask.positive)
  refine ⟨signs ne, bundle p v cont, fun V m u hu b M _ _ => ?_⟩
  let post : Tape (Shape d) L := ⟨u, fun x => hu.norm_map_of_map_zero (map_zero u) x⟩
  refine ⟨spliceGate p ((axis hmask.safe).trans post) b, fun g r hr => ?_⟩
  obtain ⟨_, ha, k⟩ := hv g
  exact read m (fits basic hmask post (v g) g ha k) ne b M hr

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Costume
