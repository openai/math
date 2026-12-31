module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ArchInd
import OAI.NumberTheory.Langlands.LinearCharacter
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Pulse.LongPulse
import OAI.NumberTheory.Langlands.ParamBasic

/-!
# Transfer arch prices

The mixed arch tensor prices give a floor. Uses the local shift-price as
a linear functional on Weil characters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open Langlands

open Langlands.GlobalLanglandsGroup _root_.NumberField _root_.MeasureTheory
open scoped ComplexConjugate

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}

structure GammaRules (e : ClosureHom ℚ F) : Prop where
  local_add (v : InfinitePlace F) (P Q : Param (LocalWeil v.Comp)) :
    (P+Q).shifts = P.shifts + Q.shifts
  card (P : Param (ZF K e)) : (shifts P).card = Module.finrank ℚ F * P.dim
  re {P : Param (ZF K e)} : P.Unitary → ∀ μ ∈ shifts P, 0 ≤ μ.re
  dual {P : Param (ZF K e)} : P.Unitary → shifts P.dual = (shifts P).map conj
  ind (P : Param (ZF K e)) : shifts (P.ind (axis K e).map) = shifts P

class GammaLaws : Prop where
  rules {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F) : GammaRules K e

variable {K}

def ReadsArch (D : Param K → EulerData ℚ) : Prop :=
  ∀ Q, (D Q).shifts = shifts (Q.comp (π K))

section
variable [GammaLaws K]

lemma shifts_add (P Q : Param (ZF K e)) : shifts (P+Q) = shifts P + shifts Q := by
  simp [shifts, Param.locInf, (GammaLaws.rules (K := K) e).local_add, Finset.sum_add_distrib]

private lemma linear_price (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [HasLoc K] [GammaLaws K] (v : InfinitePlace ℚ) (f : ℂ → ℝ) :
    ∃ L : (LocalWeil v.Comp → ℂ) →ₗ[ℂ] ℂ, ∀ Q : Param (ZF K (.id ℚ)),
      L (Q.locInf v).char = tally (shifts Q) f := by
  obtain ⟨L, hL⟩ := Param.exists_linear_char
    (fun P : Param (LocalWeil v.Comp) => Complex.ofReal (tally P.shifts f))
    (fun P Q => by
      rw [(GammaLaws.rules (K := K) (.id ℚ)).local_add v P Q, tally_add_left,
        Complex.ofReal_add])
  exact ⟨L, fun Q => by
    rw [hL, shifts, Fintype.sum_unique, Subsingleton.elim v default]⟩

end

namespace ProbeData

open MeasureTheory.Langlands

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
  {d : ProbeData ι (fieldMask e)} {P : d.I ⊕ d.J → Param (ZF K e)}
  {m : Modulation (fieldMask e)}

/-- Pulse price. -/
def charge (d : ProbeData ι (fieldMask e)) (P : d.I ⊕ d.J → Param (ZF K e)) (p : Pulse)
    (i : d.I) (j : d.J) : ℝ :=
  2 * tally (shifts (d.duo P i j)) p.arch /
    (Module.finrank ℚ F * (d.size (.inl i) * (d.size (.inr j) : ℝ)))

private lemma mix_le {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S}
    {m : Modulation S} (h : d.Basic) (hm : m.Basic) {b : ℝ} {c : d.I → d.J → ℝ}
    (hle : ∀ a, b ≤ d.mix a c) :
    m.mass * b ≤ ∑ i, ∑ j, d.pairMass m i j * c i j := by
  have hi i j : Integrable (fun a => ‖d.joint m i j a‖ ^ 2 * c i j) (haarProb S) :=
    (((h.lc_joint hm i j).continuous.norm.pow 2).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi' i := integrable_finsetSum Finset.univ (fun j _ => hi i j)
  simp_rw [Modulation.mass, pairMass, ← integral_mul_const,
    ← integral_finsetSum _ (fun j _ => hi _ j),
    ← integral_finsetSum _ (fun i _ => hi' i)]
  refine integral_mono ?_ (integrable_finsetSum _ (fun i _ => hi' i)) (fun a => ?_)
  · exact ((hm.lc.continuous.pow 2).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · simpa only [mix, norm_joint_sq, Finset.mul_sum, mul_assoc] using
      mul_le_mul_of_nonneg_left (hle a) (sq_nonneg (m.b a))

namespace Primed

variable [Stabilizers K] [PeriodRings] [GammaLaws K]

private lemma price_ind (h : d.Primed P) {p : Pulse} (hp : p.Basic) (i j) :
    tally (shifts ((d.both P i j).ind (axis K e).map)) p.arch =
      2 * tally (shifts (d.duo P i j)) p.arch := by
  rw [(GammaLaws.rules e).ind, both, shifts_add,
    (GammaLaws.rules e).dual (h.unitary_duo ..), tally_add_left, tally_map, two_mul]
  simp [hp.arch_conj]

variable [MeasurableSpace K] [BorelSpace K] [LocCompatible K]

private lemma transfer {D : Param K → EulerData ℚ} (hD : ReadsArch D)
    (h : d.Primed P) (hm : m.Basic)
    (I : Type) [Fintype I] (Q : I → Param K) (a : I → ℝ)
    (he : ∀ k, (d.theta (d.face P) m k : ℂ) = ∑ i, a i * (Q i).char k) (f : ℂ → ℝ) :
    2 * (Module.finrank ℚ F : ℝ)^2 * (∑ i, a i * tally (D (Q i)).shifts f) =
      ∑ i, ∑ j, d.factor m i j *
        tally (shifts ((d.both P i j).ind (axis K e).map)) f := by
  let v : InfinitePlace ℚ := default
  have hv : v.IsReal := IsTotallyReal.isReal v
  obtain ⟨L, hL⟩ := linear_price K v f
  have he' :
      (2 * (Module.finrank ℚ F : ℂ)^2) •
        (∑ i, (a i : ℂ) • (((Q i).comp (π K)).locInf v).char) =
      ∑ i, ∑ j, (d.factor m i j : ℂ) •
        (((d.both P i j).ind (axis K e).map).locInf v).char := by
    funext w
    have hz := h.dawn_signal hm (locInf K (.id ℚ) v w)
      (dawn_loc (K := K) (.id ℚ) hv w)
    rw [he] at hz
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact hz
  have hc := congrArg L he'
  simp only [map_sum, map_smul, hL, smul_eq_mul] at hc
  simp_rw [hD _]
  exact_mod_cast hc

lemma floor {D : Param K → EulerData ℚ} (hD : ReadsArch D) (h : d.Primed P)
    {p : Pulse} (hp : p.Basic) {b : ℝ} (hle : ∀ a, b ≤ d.mix a (d.charge P p)) :
    d.Floor (d.face P) D p b := by
  intro m hm _ I _ Q a he
  refine (mix_le h.toBasic hm hle).trans (le_of_eq ?_)
  have eq := h.transfer hD hm I Q a he p.arch
  simp_rw [h.price_ind hp] at eq
  have hn : (Module.finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  apply mul_left_cancel₀ hn
  rw [index_fieldMask]
  conv_rhs =>
    rhs; rhs
    arg 2; ext i
    rw [mul_left_comm]
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc, mul_comm (_ * _) 2, ← pow_two, eq]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [charge, factor, div_mul_eq_div_mul_one_div]
  field_simp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Primed
