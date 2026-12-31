module

public import OAI.NumberTheory.Langlands.Heart
import OAI.NumberTheory.Langlands.AFExact
public import OAI.NumberTheory.Langlands.PriceDefs
import OAI.NumberTheory.Langlands.Price.D

/-!
# Turning rank constraints into complex equalities

If `P.r q X ≤ turnIm q z` for all q near p with equality at p,
then the p-window has charge exactly z.
-/

namespace OAI.NumberTheory.Langlands.Price

open Filter Topology

variable {C : TriCat.{0}} (P : Price C) {p q : ℝ}

public lemma turn_upper_le (h : q - 1 ≤ p) (k : p ≤ q + 1) (X : C) :
    turnIm q (P.Z (P.upper p X)) ≤ P.D q X :=
  P.turnIm_le_D_of_ext (P.cut p X).ext
    (P.high_ge (P.high_mono (P.upper_high p X) h))
    (P.low_mono (P.lower_low p X) k)

public lemma turn_piece_le (h : q - 1 ≤ p) (k : p ≤ q + 1) (X : C) :
    turnIm q (P.Z (P.piece p (p+1) X)) ≤ P.r q X := by
  rw [P.r_eq]
  apply le_trans _ (add_le_add (P.turn_upper_le h k X)
    (P.turn_upper_le (p := p+1) (by linarith) (by linarith) X))
  rw [turnIm_add_one, P.add (P.cut_upper (a := p) (b := p+1) (by linarith) X).ext, turnIm_add]
  linarith


public theorem turn_tangent {z : ℂ} (e : turnIm p z = 0)
    (h : ∀ᶠ q in 𝓝 p, turnIm q z ≤ 0) : z = 0 := by
  open Real in
  have h' : ∀ᶠ d in 𝓝 (0:ℝ), sin (π*d)*turnRe p z = 0 := by
    have hl : Tendsto (p - ·) (𝓝 0) (𝓝 p) := by
      simpa using tendsto_const_nhds (x := p) |>.sub (tendsto_id (x := 𝓝 (0:ℝ)))
    have hr : Tendsto (p + ·) (𝓝 0) (𝓝 p) := by
      simpa using tendsto_const_nhds (x := p) |>.add (tendsto_id (x := 𝓝 (0:ℝ)))
    filter_upwards [hl.eventually h, hr.eventually h] with d l r
    rw [turnIm_change _ p, e, sub_sub_cancel] at l
    rw [turnIm_change _ p, e, show p-(p+d) = -d by ring, mul_neg, sin_neg] at r
    linarith
  obtain ⟨d, hd, d0, d1⟩ := ((h'.filter_mono (nhdsWithin_le_nhds
      (s := Set.Ioi (0:ℝ)))).and (show ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Set.Ioo 0 1
      from Ioo_mem_nhdsGT zero_lt_one)).exists
  have he := (mul_eq_zero.mp hd).resolve_left
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos d0)
      ((mul_lt_mul_of_pos_left d1 Real.pi_pos).trans_eq (mul_one _))).ne'
  simpa [he, e] using (turnRe_add_turnIm p z).symm

public theorem torque {X : C} {z : ℂ} (e : P.r p X = turnIm p z)
    (h : ∀ᶠ q in 𝓝 p, P.r q X ≤ turnIm q z) :
    P.Z (P.piece p (p+1) X) = z := by
  apply sub_eq_zero.mp
  refine turn_tangent (p := p) (by rw [turnIm_sub, ← e]; exact sub_self _) ?_
  filter_upwards [h, Ioo_mem_nhds (show p-1 < p by linarith)
    (show p < p+1 by linarith)] with q hq h'
  rw [turnIm_sub]
  exact sub_nonpos.mpr ((P.turn_piece_le (by linarith [h'.2]) (by linarith [h'.1]) X).trans hq)

end OAI.NumberTheory.Langlands.Price

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Limits
open scoped Ac

variable {C : TriCat.{0}} {P : Price C} {p : ℝ}
variable {X Y Q : P.heart p} {f : Mor X Y} {g : Mor Y Q}


private lemma tail (s : ExactA f g) (h : g.Epic) :
    C.tri f.range.incl.unheart g.unheart := by
  rw [s.range]
  exact Cuts.shortExact_iff.mp ⟨g.ker.incl_monic, g.exact_ker, h⟩

public lemma Z_cok (s : ExactA f g) (h : g.Epic)
    {A : C} {m : Y.1 ⟶ A} (t : C.tri f.unheart m) :
    P.Z (P.piece p (p+1) A) = P.Z Q.1 := by
  obtain ⟨K, _, r⟩ := C.cone f.factor.unheart
  have sk := (Cuts.shortExact_iff.mp f.short_factor).susp r
  have w : P.IsCut (p+1) K A Q.val :=
    ⟨P.high_shift sk f.ker.obj.prop.1 le_rfl, Q.prop.2,
      r.oct_ext (tail s h) (by rw [← Mor.unheart_seq, Mor.factor_incl]; exact t)⟩
  have ha := P.high_ext w.ext (P.high_mono w.1 (by linarith)) Q.prop.1
  exact P.Z_iso ((P.lower_iso _ (P.upper_high_iso ha).some).some.trans
    (((P.cut (p+1) A).iso w).2.some))

public lemma short_of_charge (s : ExactA f g) (h : g.Epic)
    (e : P.Z Y.val = P.Z X.val + P.Z Q.val) :
    ShortExactA f g := by
  rw [P.add (tail s h).ext, P.add (Cuts.shortExact_iff.mp f.short_factor).ext] at e
  have zero : IsZero f.ker.obj.val := by
    by_contra hne
    obtain ⟨_, _, hn, _⟩ := P.sector_le le_rfl f.ker.obj.prop hne
    apply (norm_pos_iff.mp hn)
    simpa using add_right_cancel e.symm
  refine ⟨?_, s, h⟩
  exact f.exact_ker.monic_iff.mpr (Mor.unheart_inj (zero.eq_of_src _ _))

end OAI.NumberTheory.Langlands.Price
