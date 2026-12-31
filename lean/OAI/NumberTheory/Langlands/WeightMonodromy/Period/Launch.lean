module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Draw
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Pipeline
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Spread.AwayInput
public import OAI.NumberTheory.Langlands.Jordan.Defs

/-!
# Applying the period pipeline

Given drawings satisfying a local frame condition, derive power
and Jordan estimates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open Module _root_.Matrix

/-- Placeholder for the local period frame property, on matrices. -/
structure LocalCheck where
  check (p : ℕ) [Fact p.Prime]
    {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    (base : ClosureHom ℚ_[p] L) (f : ℕ)
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {d : ℕ}
    (A : AbsGal L → BoxMat d K) (Φ N : BoxMat d K) : Prop

variable (C : LocalCheck)

def Spread.Valid (P : Spread) (s : Sheet P.E (AbsGal P.F) P.d) : Prop :=
  C.check P.p P.base P.f (fun g => s.ι.mapMatrix (s.A (P.loc.galMap g)))
    (s.ι.mapMatrix s.Φ) (s.ι.mapMatrix s.N)

def LocalCheck.accepts (P : Spread) : Prop :=
  P.Valid C P.first ∧
    (P.second.ell = P.p → P.Valid C P.second) ∧
    (P.second.ell ≠ P.p → P.AwayInput)

variable {F : Type} [Field F] [NumberField F] {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {σ : AlgClosure ℚ →+* QpBar p}
  {X' : FRep (QpBar p') (AbsGal F)} {σ' : AlgClosure ℚ →+* QpBar p'}
  {α d : ℕ} {E : LField}

variable (p F) in
/-- The localization shared between sheets. -/
structure Launch where
  L : Type
  [field : NontriviallyNormedField L]
  [localFld : LocalFld L]
  [ultra : IsUltrametricDist L]
  base : ClosureHom ℚ_[p] L
  iso : Isometry base.base
  loc : ClosureHom F L
  f : ℕ
  q_eq : resCard L = p ^ f

attribute [instance] Launch.field Launch.localFld Launch.ultra

def Draw.Present (D : Draw X' σ' E d) (W : Launch F p) : Prop :=
  D.s.Fills D.s.N D.s.coᶜ ∧
    C.check p W.base W.f (fun g => D.s.ι.mapMatrix (D.s.A (W.loc.galMap g)))
      (D.s.ι.mapMatrix D.s.Φ) (D.s.ι.mapMatrix D.s.N)

def Draw.Direct (D : Draw X' σ' E d) (W : Launch F p) : Prop :=
  ∀ (n : ℕ) (w : AbsGal W.L),
    AbsGal.degree W.L w = Multiplicative.ofAdd (n : ZHat) →
      proj D.s.co * D.s.A (W.loc.galMap w) = D.s.power n

def Draw.Fits (D : Draw X' σ' E d) (W : Launch F p) : Prop :=
  (p' = p → D.Present C W) ∧
    (p' ≠ p → D.Direct W)

namespace Launch

variable {C} {W : Launch F p} {D : Draw X σ E d}
    (hd : 0 < d) (h : D.Fits C W)

/-- The spread for testing the two sheets. -/
def spread (α : ℕ) (hd : 0 < d) (h : D.Fits C W) (D' : Draw X' σ' E d) : Spread where
  p := p
  F := F
  E := E
  L := W.L
  base := W.base
  isometry_base := W.iso
  loc := W.loc
  f := W.f
  q_eq := W.q_eq
  α := α
  d := d
  d_pos := hd
  first := D.s
  second := D'.s
  first_ell := D.ell
  first_N := (h.1 rfl).1

variable {D' : Draw X' σ' E d}

lemma accepts (h' : D'.Fits C W) : C.accepts (spread α hd h D') :=
  ⟨(h.1 rfl).2, fun he => (h'.1 (D'.ell.symm.trans he)).2,
   fun he => h'.2 (fun he' => he (D'.ell.trans he'))⟩

lemma goodTrace (hl : Link X σ X' σ' α E) : (spread α hd h D').GoodTrace := by
  obtain ⟨c, hc, ht⟩ := hl
  refine ⟨c, hc, ht.mono ?_⟩
  rintro u ⟨hu, hu', ht⟩
  constructor
  · rintro ⟨⟩
    · exact D.unram _ hu
    · exact D'.unram _ hu'
  · intro hp
    obtain ⟨t, h1, h2, h3⟩ := ht hp
    refine ⟨t, h3, ?_⟩
    rintro ⟨⟩
    · exact D.trace_at _ hu _ h1
    · exact D'.trace_at _ hu' _ h2

variable {Y : Type} [AddCommGroup Y] [Module (QpBar p) Y] {T R : End (QpBar p) Y}

include hd h in
lemma bound (pipe : Pipeline C.accepts) (hl : Link X σ X σ α E)
    (hs : D.Supports T R) {β : QpBar p}
    {y} (hy : T y = β • y) (hy₀ : y ≠ 0) :
    IsIntegral ℤ β ∧ AllNormLe β ((resCard W.L : ℝ) ^ α) := by
  obtain ⟨V, _, _, b, π, L, hp, -⟩ := hs
  exact projected_bound
    (pipe.powers (goodTrace hd h hl) (accepts hd h h)) hp hy hy₀

open _root_.NumberField Polynomial

variable [FiniteDimensional (QpBar p) Y]

omit [NumberField F] in
private lemma counts {β : AlgClosure ℚ} {n m : ℕ}
    (hs : D.Supports T ((T - σ β • 1) ^ n))
    {a b : 𝓞 E} (ha : E.emb a = E.emb b * β) (hb : E.emb b ≠ 0)
    (P : Polynomial (𝓞 E)) (hP : P = (Polynomial.C b * Polynomial.X - Polynomial.C a)^n)
    (hm : P.natDegree < m) :
    ∃ I ⊆ D.s.co, D.s.Fills (D.s.combine (fun i : Fin m => P.coeff i)) I ∧
      (D.s.co \ I).card = Jordan.nullity T (σ β) n ∧
      I.card = finrank (QpBar p) Y - Jordan.nullity T (σ β) n := by
  let f := σ.comp (E.emb.comp (algebraMap (𝓞 E) E))
  have e : ∑ i : Fin m, f (P.coeff i) • T ^ i.val =
      f b ^ n • ((T - σ β • 1) ^ n) := by
    have h : (P.map f).natDegree < m := lt_of_le_of_lt natDegree_map_le hm
    have hab : f a = f b * σ β := by
      change σ (E.emb a) = _
      rw [ha, map_mul]
      rfl
    simp only [← coeff_map]
    rw [Fin.sum_univ_eq_sum_range (fun i => (P.map f).coeff i • T ^ i)]
    rw [← aeval_eq_sum_range' h, hP, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_mul, map_C, map_C, map_X, hab, map_pow, map_sub, map_mul,
      aeval_C, aeval_X, aeval_C, ← smul_pow, smul_sub, smul_smul,
      Algebra.smul_def, Algebra.smul_def, mul_one]
  have hz : f b ^ n ≠ 0 := pow_ne_zero _ ((map_ne_zero σ).mpr hb)
  obtain ⟨V, _, _, c, π, L, hp, t, ht⟩ := hs
  obtain ⟨I, hs, hf, hi, hc⟩ := hp.tally (fun i : Fin m => P.coeff i) _
    (fun i => D.emb _) _ e (by rw [LinearMap.range_smul _ _ hz]; exact ht)
  refine ⟨I, hs, hf, ?_⟩
  rw [Jordan.nullity, End.genEigenspace_nat,
    hc, hi, LinearMap.ker_smul _ _ hz, LinearMap.range_smul _ _ hz,
    ← LinearMap.finrank_range_add_finrank_ker ((T - σ β • 1) ^ n : End (QpBar p) Y),
    Nat.add_sub_cancel]
  exact ⟨rfl, rfl⟩

variable {Y' : Type} [AddCommGroup Y'] [Module (QpBar p') Y'] [FiniteDimensional (QpBar p') Y']
    {T' : End (QpBar p') Y'}

include hd h in
lemma ranks (pipe : Pipeline C.accepts) (hl : Link X σ X' σ' α E)
    (h' : D'.Fits C W)
    {β : AlgClosure ℚ} {n : ℕ} (hβ : β ∈ E.subfield)
    (hs : D.Supports T ((T - σ β • 1) ^ n))
    (hs' : D'.Supports T' ((T' - σ' β • 1) ^ n)) :
    Jordan.nullity T' (σ' β) n ≤ Jordan.nullity T (σ β) n ∧
      finrank (QpBar p') Y' - Jordan.nullity T' (σ' β) n ≤
        finrank (QpBar p) Y - Jordan.nullity T (σ β) n := by
  obtain ⟨x, hx⟩ := LField.mem_subfield.mp hβ
  obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective (𝓞 E) x
  have hb₀ : (b : E) ≠ 0 := fun h => nonZeroDivisors.ne_zero hb (Subtype.ext h)
  have hb₁ : E.emb b ≠ 0 := (map_ne_zero E.emb).mpr hb₀
  have ha : E.emb a = E.emb b * β := by
    rw [← hx, ← map_mul, mul_comm]
    exact congrArg E.emb ((div_eq_iff hb₀).mp he)
  let P := (Polynomial.C b * Polynomial.X - Polynomial.C a)^n
  let m := max d P.natDegree
  have hm : P.natDegree < m + 1 := Nat.lt_succ_of_le (le_max_right ..)
  obtain ⟨I, hI, hf, hc, hi⟩ := counts hs ha hb₁ P rfl hm
  obtain ⟨I', hI', hf', hc', hi'⟩ := counts hs' ha hb₁ P rfl hm
  have test := pipe.ranks (goodTrace hd h hl) (accepts hd h h')
    ⟨m, le_max_left .., fun i => P.coeff i, I, I', hI, hI', hf, hf'⟩
  rw [← hi, ← hi', ← hc, ← hc']
  exact ⟨test.2, test.1⟩

end Launch

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
