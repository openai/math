module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Refinement
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Fill
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.BudgetBasic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Painting resonant tests

For the two marked colors, weight the first more faintly by ε, and multiply
by the auxiliary twist, reset at the second color's anchor. This makes the
transition cost first order while its tax is second order.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData

open Target _root_.MeasureTheory Set Classical
open scoped ComplexConjugate

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {S : OpenSubgroup (AbsGal ℚ)}
    {q : Nat.Primes} {t : Target S q} {d : ProbeData ι S}
    {N : Nat.Primes → ℕ} {p : Pulse} {k : ℕ} {C : t.Cut k}

namespace Filler

open MeasureTheory.Langlands

variable (F : d.Filler N p C.V {q}) (ε : ℝ)

private def amp (g : S) : ℂ :=
  if g ∈ C.V then ε else if C.Lit g then F.ψ (t.σ⁻¹ : S) else 0

private def paint : Modulation S where
  toPulse := p
  b g := (F.ψ g * F.amp ε g).re
  toll r := if r = q then .marked t.mark else .ordinary (F.C r)

private lemma amp_invar (h : S) (hh : h ∈ C.V) (g) :
    F.amp ε (h*g) = F.amp ε g := by
  unfold amp
  exact if_congr (C.V.toSubgroup.mul_mem_cancel_left hh) rfl
    (if_congr (C.lit_mul hh g) rfl rfl)

private lemma ψ_unram (α : ClosureHom ℚ ℚ_[q.val]) {w}
    (hw : w ∈ AbsGal.inertia ℚ_[q.val]) : F.ψ (α.galMap w) = 1 := by
  apply F.twist.unram
  rwa [F.skip q (mem_singleton q), cutoff_zero]

private lemma paint_invar (α) {w} (hw : w ∈ t.J) :
    (F.paint ε).Invar (t.split.loc α w) := by
  intro g
  dsimp only [paint]
  rw [F.amp_invar ε _ (C.loc_mem α hw)]
  change (F.ψ (α.galMap w * (g : AbsGal ℚ)) * _).re = _
  rw [map_mul, F.ψ_unram α (t.mark.J_le _ hw), one_mul]

private lemma b_cold {g} (hg : g ∈ C.V) :
    (F.paint ε).b g = ε * (F.ψ g).re := by
  dsimp only [paint, amp]
  rw [ite_eq_left hg, mul_comm, Complex.re_ofReal_mul]

private lemma b_lit {g} (hg : C.Lit g) :
    (F.paint ε).b g = (F.ψ ((t.σ⁻¹*g : S) : AbsGal ℚ)).re := by
  dsimp only [paint, amp]
  rw [ite_eq_right (C.disjoint hg), ite_eq_left hg, mul_comm, ← map_mul]
  rfl

private lemma b_zero {g} (hg : ¬ C.Colored g) : (F.paint ε).b g = 0 := by
  dsimp only [paint, amp]
  rw [ite_eq_right (fun h => hg (Or.inl h)), ite_eq_right (fun h => hg (Or.inr h)),
    mul_zero, Complex.zero_re]

private lemma b_hit (α) {w} (hw : Deg q t.n w) (hh : t.Hit (t.split.loc α w))
    {g} (hg : g ∈ C.V) :
    (F.paint ε).b (t.split.loc α w * g) = (F.ψ g).re := by
  rw [F.b_lit ε (C.lit_of_hit α hw hh hg), ← mul_assoc]
  have hu := F.ψ_unram t.α (t.deg.diff hw)
  change (F.ψ (((t.α.galMap t.w)⁻¹ * α.galMap w) * g) : ℂ).re = _
  rw [map_mul, map_inv, map_mul] at hu
  rw [map_mul, map_mul, map_equal_prolongation F.ψ q α t.α w, hu, one_mul]

private lemma touch (α) {w j} (hw : Deg q j w) (hj : j ≤ k) {g}
    (hb : (F.paint ε).Both g (t.split.loc α w)) :
    (j = 0 ∧ w ∈ t.J) ∨ (j = t.n ∧ t.Hit (t.split.loc α w) ∧ g ∈ C.V) :=
  C.touch α hw hj g (by_contra fun h => hb.1 (F.b_zero ε h))
    (by_contra fun h => hb.2 (F.b_zero ε h))

private lemma toll : (F.paint ε).toll q = .marked t.mark := ite_eq_left rfl

private lemma elsewhere (r) (h : r ≠ q) :
    (F.paint ε).toll r = .ordinary (F.C r) := ite_eq_right h

private lemma paint_prepared (ht : d.Viable t) (hp : p.Basic)
    (hk : ∀ j : ℕ, j * Real.log q.val ≤ p.D → j ≤ k)
    (he : 0 < ε) : d.Prepared (F.paint ε) N := by
  refine F.prepared hp (finite_singleton _) rfl (F.amp ε) (fun _ => rfl)
    (lc_of_invar C.V (F.amp_invar ε)) (F.amp_invar ε)
    (fun g hg => (ht.no_chord g hg).elim)
    (fun r h => F.elsewhere ε r h) ?_
  intro r hr; rw [mem_singleton_iff] at hr; subst r
  have jump α {w j} (hw : (F.paint ε).Positive q w j) {g}
      (hb : (F.paint ε).Both g (t.split.loc α w)) :
      j = t.n ∧ t.Hit (t.split.loc α w) ∧ g ∈ C.V :=
    (F.touch ε α hw.degree (hk _ hw.log_le) hb).resolve_left fun h => hw.pos.ne' h.1
  refine ⟨_, F.toll ε,
    ⟨t.mark_basic, ht.away, t.split, (fun α _ => F.paint_invar ε α), ?_, ?_⟩,
    (fun α _ hw => ht.fixed _ (C.le (C.loc_mem α hw))),
    ht.wild, ht.char_J, ht.width, ?_⟩
  · intro α w g hw hb
    exact ((F.touch ε α (deg_zero.mpr hw) (Nat.zero_le _) hb).resolve_right
      fun h => t.n_pos.ne h.1).2
  · intro α w j g hw hb
    obtain ⟨rfl, hh, hg⟩ := jump α hw hb
    refine ⟨rfl, ?_, ?_⟩
    · dsimp only [mark]; rw [ite_eq_left (C.le hg)]
    · rw [F.b_hit ε α hw.degree hh hg, F.b_cold ε hg]
      simp [mul_neg_iff, he, not_lt.mpr he.le]
  · intro α w j g hw hb
    obtain ⟨rfl, hh, hg⟩ := jump α hw hb
    exact ht.transition α hw.degree hh (C.le hg)

private def base (g : S) : ℝ :=
  if g ∈ C.V then (F.ψ g).re ^ 2 else 0

private def pool : ℝ := ∫ g, F.base g ∂haarProb S

private lemma continuous_base : Continuous F.base := by
  have hm : IsLocallyConstant (fun g : S => g ∈ C.V) :=
    lc_of_invar C.V (fun _ hk _ => propext (C.V.toSubgroup.mul_mem_cancel_left hk))
  have h := hm.prodMk (F.twist.lc.comp_continuous continuous_subtype_val)
  exact (h.comp (fun z => if z.1 then z.2.re ^ 2 else 0)).continuous

private lemma square (g : S) :
    (F.paint ε).b g ^ 2 = ε^2 * F.base g + F.base (t.σ⁻¹*g) := by
  unfold base
  by_cases hl : t.σ⁻¹*g ∈ C.V
  · rw [F.b_lit ε hl, ite_eq_right (C.disjoint hl), ite_eq_left hl, mul_zero, zero_add]
  rw [ite_eq_right hl, add_zero]
  by_cases hg : g ∈ C.V
  · rw [F.b_cold ε hg, ite_eq_left hg, mul_pow]
  · rw [F.b_zero ε (not_or.mpr ⟨hg, hl⟩), ite_eq_right hg]; ring

private lemma mass :
    (F.paint ε).mass = (1+ε^2) * F.pool := by
  unfold Modulation.mass pool
  simp_rw [F.square]
  rw [integral_add, integral_const_mul, integral_mul_left_eq_self, add_mul, one_mul, add_comm]
  · exact (F.continuous_base.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  · exact (F.continuous_base.comp
      (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

private lemma tax :
    (F.paint ε).taxMass t.mark = (F.paint ε).mass * faint ε * q.val^t.n := by
  have h : (F.paint ε).mass * faint ε = ε^2 * F.pool := by
    rw [F.mass, faint]; field_simp
  rw [h, pool, ← integral_const_mul, ← integral_mul_const]
  unfold Modulation.taxMass
  congr 1; ext g
  rw [F.square]
  dsimp only [mark]
  by_cases hg : g ∈ t.U
  · have h' : t.σ⁻¹*g ∉ C.V := fun hl => C.outside hl hg
    unfold base; rw [ite_eq_left hg, ite_eq_right h', add_zero]
  · have h' : g ∉ C.V := fun hv => hg (C.le hv)
    rw [ite_eq_right hg, mul_zero, base, ite_eq_right h', mul_zero, zero_mul]

private lemma r_deg (ht : d.Viable t) (α) {w} (hw : Deg q t.n w) (i j) :
    d.r (F.paint ε) i j (t.split.loc α w) =
      if t.Hit (t.split.loc α w) then
        (F.paint ε).mass * glint ε * d.spark t i j else 0 := by
  set h := t.split.loc α w
  have branch (g) (hb : (F.paint ε).Both g h) : t.Hit h ∧ g ∈ C.V :=
    ((F.touch ε α hw C.bound hb).resolve_left (fun hz => t.n_pos.ne' hz.1)).2
  have off (g) (hb : ¬ (F.paint ε).Both g h) :
      conj (d.joint (F.paint ε) i j g) * d.joint (F.paint ε) i j (h*g) = 0 := by
    unfold joint
    by_cases hg : (F.paint ε).b g = 0
    · simp [hg]
    · have : (F.paint ε).b (h*g) = 0 := by_contra fun e => hb ⟨hg, e⟩
      simp [this]
  unfold r
  split
  · next hh =>
      have he : (F.paint ε).mass * glint ε = ε * F.pool := by
        rw [F.mass, glint]; field_simp
      rw [← Complex.ofReal_mul, he, pool, ← integral_const_mul,
        ← integral_complex_ofReal, ← integral_mul_const]
      congr 1; ext g : 1
      by_cases hg : g ∈ C.V
      · have hit : (F.paint ε).b (h*g) = (F.ψ g).re := F.b_hit ε α hw hh hg
        obtain ⟨h1, h2⟩ := ht.agree_one (C.le hg)
        obtain ⟨h3, h4⟩ := ht.agree_hit_mul hh (C.le hg)
        rw [joint, joint, hit, F.b_cold ε hg, h1, h2, h3, h4, base, ite_eq_left hg, spark]
        simp only [map_mul, Complex.ofReal_pow, Complex.ofReal_mul, Complex.conj_ofReal]
        ring
      · rw [off g (fun hb => hg (branch g hb).2), base, ite_eq_right hg, mul_zero,
          Complex.ofReal_zero, zero_mul]
  · next hh =>
      simp only [off _ (fun hb => hh (branch _ hb).1), integral_zero]

end Filler

public theorem supply_of [TwistAPI] [GateAPI] : Supply where
  ordinary {ℓ} _ {ι S d} hd h N {p} hp := by
    obtain ⟨m, he, hm, ho, hg⟩ := h.prepared_ordinary hd N hp
    exact ⟨m, he, hm, ho, hm.basic.mass_pos (g := 1) (by rw [hg]; exact one_ne_zero)⟩
  marked {ℓ} _ {ι S d} hd h {q t} ht N {ε} he {p} hp := by
    let k := max t.n ⌈p.D / Real.log q.val⌉₊
    have hk (j : ℕ) (hj : j * Real.log q.val ≤ p.D) : j ≤ k := by
      apply le_trans _ (le_max_right _ _)
      rw [← Nat.cast_le (α := ℝ)]
      apply le_trans _ (Nat.le_ceil _)
      exact (le_div_iff₀ (Real.log_pos (by exact_mod_cast q.prop.one_lt))).mpr hj
    obtain ⟨C⟩ := t.cut k (le_max_left ..)
    obtain ⟨F⟩ := h.filler hd N p C.V {q}
    have hm := F.paint_prepared ε ht hp hk he
    refine ⟨F.paint ε, rfl, hm, F.toll ε, fun r hr => ⟨_, F.elsewhere ε r hr⟩,
      hm.basic.mass_pos (g := 1) ?_, F.tax ε, F.r_deg ε ht⟩
    rw [F.b_cold ε C.V.one_mem]
    simpa using he.ne'

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData
