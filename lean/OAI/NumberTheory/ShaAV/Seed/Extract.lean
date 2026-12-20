module

public import OAI.NumberTheory.ShaAV.Seed.Center
public import OAI.NumberTheory.ShaAV.Metric.Height
import OAI.NumberTheory.ShaFiniteness.Seed.Often

/-!
# Extracting requests from marked roots

For a switch the root is already the requested point (relative to the
auxiliary origin). For ordinary points we divide the root by D, gaining
a factor D² in height and paying only a small field cost; for the reduction
we get an unspecified D-torsion offset.
-/

@[expose] public section
noncomputable section

namespace SAV.Approx

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real
open OAI.NumberTheory.ShaFiniteness.Seed (Often)

variable {X : AV} {F K : Amb} [NumberField K] {d : X.Defined F}
variable {S : Finset Nat.Primes} {u : ParamV} {p : Nat.Primes} {T : Twist (X.auto d)} {a : X}

lemma Origin.fine (h : Origin S u p T K a)
    {L : Amb} [NumberField L] (hkl : K ≤ L) {b : X} (hb : X.Rat L b)
    (bud : EndBudget S u p L) : Fine S u p T L (a + b) :=
  ⟨h.le.trans hkl, fun _ ht => (h.grid _ ht).mono hkl,
    (h.defined.mono hkl).add_auto ((X.auto_defined_of_le d (h.le.trans hkl)).mpr hb),
    (d.mono (h.le.trans (le_alg K))).rat_add h.alg (hb.mono (le_alg L)),
    bud.unram, bud.logdeg, bud.disc, bud.exc⟩

variable [MetricKit] [X.Algebraic] [X.Standard]

private lemma ordinary_offset {b : X} {e : Pad p} (hs : X.slack (.fin e) = 1)
    (hu : (World.fin e).v u.D = 1)
    (hb : X.chord (.fin e) (u.D • b) (u.D • anchor T a e) < 1) :
    ∃ τ, u.D • τ = 0 ∧ X.chord (.fin e) (a+b) (T.ctr e + τ) < 1 := by
  have eq : a + b - T.ctr e = b - anchor T a e := by unfold anchor; abel
  have hc : X.chord (.fin e) (u.D • (a+b-T.ctr e)) 0 < 1 := by
    rwa [eq, smul_sub, X.chord_sub_zero hs]
  obtain ⟨τ, ht, h⟩ := X.exists_torsion_near hs hu hc
  refine ⟨τ, ht, ?_⟩
  rw [show a+b = T.ctr e + (a+b-T.ctr e) by abel, X.chord_add_left hs, h]
  exact hc

private lemma ordinary_height (h : Origin S u p T K a)
    {b : X} (hb : X.Rat alg b)
    (ht : X.height (u.D • b) ≤ u.X^2 * u.P) :
    X.height (a+b) ≤ u.P^2 / (u.D:ℝ)^2 := by
  rw [X.height_nsmul _ hb] at ht
  apply (X.height_add_le h.alg hb).trans
  rw [le_div_iff₀ (by money only), mul_assoc, mul_comm (_ + _), mul_add]
  grw [ht, h.height]
  rw [mul_inv_cancel₀ (by money only)]
  money only

/-- The division operation allowed for ordinary requests. -/
def CanDivide (_ : X.Defined F) (S : Finset Nat.Primes) (u : ParamV) (p : Nat.Primes) : Prop :=
  ∀ (L : Amb) [NumberField L], F ≤ L → RootBudget S u p L →
    ∀ b : X, X.Rat L b →
    ∃ (H : Amb) (_ : NumberField H) (b' : X), L ≤ H ∧ EndBudget S u p H ∧
      X.Rat H b' ∧ u.D • b' = b

variable [NNData]

theorem Origin.output
    (h : Origin S u p T K a)
    (roots : Roots d S u) (div : CanDivide d S u p)
    (hd : u.dim = X.g) (hp : u.P ≤ log p.val) (hp' : log p.val ≤ 2 * u.P)
    (hs : ∀ e : Pad p, X.slack (.fin e) = 1) (hu : ¬ p.val ∣ u.D)
    (ordinary : X.sec 1 (ell u) ≤ Submodule.span ℂ
      (family u K (ell u - u.Y) (fun e : Pad p => fun _ : Unit => u.D • anchor T a e) u.P))
    (switches : ∀ τ : X, u.D • τ = 0 →
      X.sec 1 (ell u) ≤ Submodule.span ℂ
        (family u K (ordSw u) (fun e : Pad p => fun i : pair τ => anchor T a e + i.val) 1)) :
    Output S u p T := by
  have unit (e : Pad p) := (World.v_nat_unit e _).mpr hu
  have lo : 1 ≤ u.P := by money only
  constructor
  · obtain ⟨L, nL, b, hkl, hb, bud, ht, ho⟩ :=
      roots p hp hp' K h.le h.budget _ _ h.marks_one _ lo le_rfl ordinary
        (1 - (u.P^200)⁻¹) (by money only) (by rw [← hd]; exact ordinary_fraction u le_rfl)
    obtain ⟨H, nH, b', hl, bud', hb', rfl⟩ := div L (h.le.trans hkl) bud b hb
    exact ⟨H, nH, a+b', h.fine (hkl.trans hl) hb' bud',
      ordinary_height h (hb'.mono (le_alg H)) ht,
      ((ho ()).mono hl).imp le_rfl (fun e => ordinary_offset (hs e) (unit e))⟩
  · intro τ ht
    have sep : ∀ e : Pad p, ∀ x y : X,
        u.D • x = u.D • y → x ≠ y → X.chord (.fin e) x y = 1 :=
      fun e _ _ he hne => X.torsion_sep (hs e) (unit e) hne he
    have := pair_nonempty τ
    obtain ⟨L, nL, b, hkl, hb, bud, htb, ho⟩ :=
      roots p hp hp' K h.le h.budget _ _ (h.marks_pair ht sep) _ le_rfl lo (switches τ ht)
        _ u.f_pos.le (by rw [← hd]; exact switch_fraction u)
    have freq (t : X) (hm : t ∈ pair τ) : Often L u.f
        (fun e : Pad p => X.chord (.fin e) (a+b) (T.ctr e + t) < 1) := by
      refine (ho ⟨t,hm⟩).imp le_rfl (fun e he => ?_)
      rw [show T.ctr e + t = a + (anchor T a e + t) by unfold anchor; abel,
        X.chord_add_left (hs e)]
      exact he
    refine ⟨L, nL, a+b, h.fine hkl hb (after_root bud), ?_, ?_, freq τ (by simp)⟩
    · grw [X.height_add_le h.alg (hb.mono (le_alg L)), h.height, htb]
      money only
    · simpa using freq 0 (by simp)

end SAV.Approx
