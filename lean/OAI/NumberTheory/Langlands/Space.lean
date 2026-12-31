module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Setting
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Admit
import OAI.NumberTheory.Langlands.PhaseFold

/-!
# Filling remaining space at the anchor
-/

set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.PhaseData.Valid

variable {G : Type*} [Finite G] {P : PhaseData G}
    {w : ℝ}

private lemma block (h : P.Valid) (he : P.e = 1) (a : ℝ) (hw : 0 ≤ w) (r) :
    P.peak ((Band.Ico a (a + P.L)).profile w) r ≤ w := by
  have hh := h.peak_short (b := w)
    (fun _ _ => (Band.profile_apply_le ..).trans (max_le le_rfl hw))
    ((Band.Ico a (a + P.L)).support_profile_le w) r
  simpa [he] using hh

variable {J : Band G} {B : ℝ}

private lemma fill (h : P.Valid) (he : P.e = 1) (hw : 0 ≤ w) (hJ : J.span ≤ P.L)
    (hB : w * P.L ≤ B) :
    ∃ y, Disjoint (J.profile w) y ∧ (J.profile w).mass + y.mass = Nat.card G * B ∧
      ∀ r, P.peak (J.profile w ⊔ y) r ≤ B / P.L := by
  let u := B / P.L - w
  have hu : 0 ≤ u := sub_nonneg.mpr ((le_div_iff₀ h.L_pos).mpr hB)
  let I : Band G := Band.Ico J.left (J.left + P.L)
  let a := J.left + P.L
  let K : Band G := Band.Ico a (a + P.L)
  have hI : J ≤ I :=
    J.le_hull.trans (Band.Ico_mono le_rfl (sub_le_iff_le_add'.mp hJ))
  have hK : Disjoint I K := Band.disjoint_iff.mpr fun _ _ h1 h2 => not_le_of_gt h1.2 h2.1
  let y := (I \ J).profile w ⊔ K.profile u
  have hd : Disjoint (J.profile w) y :=
    (Band.disjoint_profile disjoint_sdiff_self_right _ _).sup_right
      (Band.disjoint_profile (hK.mono_left hI) _ _)
  have eq : J.profile w ⊔ y = I.profile w + K.profile u := by
    unfold y
    rw [← sup_assoc, ← Band.profile_sup, sup_sdiff_cancel' le_rfl hI,
      StepProfile.sup_eq_add (Band.disjoint_profile hK ..)]
  have e : w + u = B / P.L := add_sub_cancel ..
  refine ⟨y,hd,?_,fun r => ?_⟩
  · rw [← StepProfile.mass_add, ← StepProfile.sup_eq_add hd, eq, StepProfile.mass_add,
      Band.mass_profile, max_eq_left hw, Band.mass_profile, max_eq_left hu,
      Band.mass_Ico, Band.mass_Ico, add_sub_cancel_left, add_sub_cancel_left,
      max_eq_left h.L_pos.le, ← add_mul, e, mul_left_comm, div_mul_cancel₀ _ h.L_pos.ne']
  · rw [eq, ← e]
    exact (P.peak_add_le h.L_pos ..).trans (add_le_add (block h he _ hw _) (block h he _ hu _))

end OAI.NumberTheory.Langlands.PhaseData.Valid

@[expose] public section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

class OrbitLaw : Prop where
  valid (K : GField) (v : FinPlace K) : v.phaseData.Valid

variable {K P : GField} {r : Request K P} {s : Press r}

namespace Press.Law

lemma star_L (hs : s.Law) : (r.phase s.star).L = logPrime r.anchor := by
  change logPrime (s.star.restrict _).p = _
  rw [FinPlace.p_restrict, hs.prime]

lemma star_e (hs : s.Law) : (r.phase s.star).e = 1 := by
  change (r.basePlace s.star).ramIdx ℚ = _
  apply hs.valid.unram
  rw [FinPlace.restrict_rat, Request.basePlace, FinPlace.p_restrict, hs.prime]

end Press.Law

def FitsPeak (s : Press r) (B : ℝ) (x : StepProfile K.G) : Prop :=
  ∀ a, (r.phase s.star).peak x a * logPrime r.anchor ≤ B

variable [OrbitLaw] {B : ℝ} {x y : StepProfile K.G}

lemma Press.phase_valid (s : Press r) : (r.phase s.star).Valid := OrbitLaw.valid _ _

lemma FitsPeak.mono (hx : FitsPeak s B x) (hs : s.Law) (hy : y ≤ x) :
    FitsPeak s B y := fun a => by
  have hL := s.phase_valid.L_pos
  exact (mul_le_mul_of_nonneg_right ((r.phase s.star).peak_mono hL hy a)
    (hs.star_L ▸ hL.le)).trans (hx a)

lemma FitsPeak.cost (hx : FitsPeak s B x) (hs : s.Law) :
    (r.phase s.star).cost x ≤ B := by
  have hL := s.phase_valid.L_pos
  nth_rw 1 [← div_mul_cancel₀ B hL.ne']
  apply s.phase_valid.cost_le
  intro a
  rw [hs.star_e, Nat.cast_one, one_mul, le_div_iff₀ hL, hs.star_L]
  exact hx a

lemma FitsPeak.admit (hx : FitsPeak s B x) (hs : s.Law) {D} (hD : B ≤ D) :
    Admit r D x := by
  intro b g
  let z := r.phase s.star
  have hL := s.phase_valid.L_pos
  have h := (z.le_fold hL x b g).trans (z.le_peak hL ..)
  exact (mul_le_mul_of_nonneg_right h (hs.star_L ▸ hL.le)).trans ((hx _).trans hD)

/-- Obtain a second profile for filling a prefix width B. -/
lemma Press.Law.partner (hs : s.Law) {J : Band K.G} {w}
    (hw : 0 ≤ w) (hJ : J.span ≤ logPrime r.anchor) (hB : w * logPrime r.anchor ≤ B) :
    ∃ y, Disjoint (J.profile w) y ∧ (J.profile w).mass + y.mass = K.d * B ∧
      FitsPeak s B (J.profile w ⊔ y) := by
  rw [← hs.star_L] at hJ hB
  obtain ⟨y,hd,hm,hp⟩ := s.phase_valid.fill hs.star_e hw hJ hB
  rw [K.card_G] at hm
  refine ⟨y,hd,hm,fun a => ?_⟩
  rw [← hs.star_L]
  exact (le_div_iff₀ s.phase_valid.L_pos).mp (hp a)

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
