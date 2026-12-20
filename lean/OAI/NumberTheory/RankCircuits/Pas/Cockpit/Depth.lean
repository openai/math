/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Deck
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Tint

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Square Pas
set_option synthInstance.maxSize 4096

namespace Square.Station
open Classical
variable (z : Station) {p : HPrime}

@[internal] def MatchDepth (e : ℕˢ) (A B : z.localMat p) : Prop :=
  ★(∀ v σ i j, ‖verticalAt v σ (A v σ i j - B v σ i j)‖ ≤ (p.val : ℝ)⁻¹ ^ e)

@[internal] def MatchTint (e : ℕˢ) (A B : z.localMat p) : Prop :=
  ★(∀ v σ, clipMat (verticalAt v σ) e (A v σ) = clipMat (verticalAt v σ) e (B v σ))

variable {z} {A B : z.localMat p}

lemma matchTint_iff (e) (ha : z.OkLocal A) (hb : z.OkLocal B) :
    z.MatchTint e A B ↔ z.MatchDepth e A B := by
  standardize with ha hb
  exact forall₂_congr fun v σ => clipMat_eq e (w := verticalAt v σ) (ha v σ) (hb v σ)

lemma MatchDepth.gain {e} (h : z.MatchDepth e A B) :
    z.OkLocal (z.vertical p (z.powMat p (-(e : ℤˢ))) * (A-B)) := by
  have f := z.finite
  standardize with f h
  intro v σ i j
  let := @Fintype.ofFinite _ f
  rw [← verticalAt_apply]
  have := p.prop.pos
  have g := (inv_mul_le_one₀ (by positivity : 0 < (p.val:ℝ)⁻¹ ^ e)).mpr (h v σ i j)
  simpa [cp_norm_p] using g


lemma MatchDepth.dvd {e} (h : z.MatchDepth e A B) :
    ∃ C, z.OkLocal C ∧ A-B = z.vertical p (z.powMat p e) * C := by
  refine ⟨_,h.gain,?_⟩
  rw [← Params.table_assoc,← z.vertical_mul,← z.powMat_add,add_neg_cancel,
    z.powMat_zero,z.vertical_one,z.one_mulL]

end Square.Station

namespace Pas.Deck
variable {z : Archive} {p : HPrime} {X : z.main.H.Obj} {K : Deck z p X}
variable {e : ℕˢ} {A B : z.main.localMat p}

lemma spin_congr (he : K.depth e = 0) (ha : z.main.OkLocal A)
    (hb : z.main.OkLocal B) (h : z.main.MatchDepth e A B) :
    K.spin A = K.spin B := by
  obtain ⟨C,hc,eq⟩ := h.dvd
  rw [← sub_eq_zero,← K.spin_sub ha hb,eq,K.spin_mul (.depth _) hc,← depth,he,zero_mul]

lemma spin_clip (he : K.depth e = 0) (ha : z.main.OkLocal A)
    (hb : z.main.OkLocal B) (h : z.main.MatchTint e A B) :
    K.spin A = K.spin B :=
  spin_congr he ha hb ((Station.matchTint_iff e ha hb).mp h)

end Pas.Deck
end OAI.NumberTheory.RankCircuits
