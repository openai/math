module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Stabilize
public import OAI.NumberTheory.Langlands.FRep.TraceDefs
public import OAI.NumberTheory.Langlands.PowerSaving
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Rep
public import OAI.NumberTheory.Langlands.PlacesCompletion
public import Mathlib.NumberTheory.NumberField.House
import OAI.NumberTheory.Langlands.Trace
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective
import OAI.NumberTheory.Langlands.FRep.Basic

/-!
# Generic divisibility as polarity for normalized rows
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open ArithmeticGeometry.Langlands Langlands
open _root_.NumberField _root_.Filter

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

@[expose] public section

/-- Polarity on degree-one places, outside power-saving exceptions. -/
def Solid (P : FinPlace F → Prop) : Prop :=
  ∃ b : Bool, ∀ᶠ q in powerSaving, ∀ v, v.p = q → v.q = q.val → (P v ↔ b)

/-- Sign on an array of coefficients. -/
def Plus (c : FinPlace F → 𝓞 E) (v : FinPlace F) : Prop :=
  IsIntegral ℤ ((c v : E) / v.p.val)

/-- Normalized input. -/
structure Ink {u : FinPlace E} (R : Rows (AbsGal F) u.Comp) (c : FinPlace F → 𝓞 E)
    : Prop where
  spans : R.Spans
  finite : R.rep.FinitelyRamified
  growth : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ v in degreeOne F,
    algebraMap E u.Comp (c v : E) = R.coeff v.aFrob ∧
    house (c v : E) ≤ (v.q : ℝ)^B

def SolidInk (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] {u : FinPlace E}
    {R : Rows (AbsGal F) u.Comp} {c}, Ink R c → Solid (Plus c)

end

/-- Push degree-one events to primes. -/
public theorem push {P : FinPlace F → Prop} (h : ∀ᶠ v in degreeOne F, P v) :
    ∀ᶠ q in cofinite, ∀ v, v.p = q → v.q = q.val → P v := by
  rw [eventually_degreeOne_iff, eventually_cofinite] at h
  rw [eventually_cofinite]
  refine (h.image FinPlace.p).subset ?_
  rintro q (hq : ¬ ∀ v, _)
  push Not at hq
  obtain ⟨v,rfl,hv,bad⟩ := hq
  exact ⟨v, fun h => bad (h hv), rfl⟩

public theorem Solid.congr {P Q : FinPlace F → Prop} (h : Solid P)
    (he : ∀ᶠ v in degreeOne F, P v ↔ Q v) :
    Solid Q := by
  obtain ⟨b,h⟩ := h
  refine ⟨b,?_⟩
  filter_upwards [h,powerSaving_le_cofinite (push he)] with q hp hq v hv hqv
  exact (hq v hv hqv).symm.trans (hp v hv hqv)

public theorem small_multiplier {q : ℕ} (hq : q.Prime) {d : ℤ} (hd : d ≠ 0)
    (lt : d.natAbs < q) {x : E} (h : IsIntegral ℤ (q * x)) (g : IsIntegral ℤ (d * x)) :
    IsIntegral ℤ x := by
  have cop : IsCoprime (q : ℤ) d := by
    rw [(Nat.prime_iff_prime_int.mp hq).coprime_iff_not_dvd]
    rintro ⟨a,rfl⟩
    apply (not_le_of_gt lt) (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) _)
    simp [Int.natAbs_mul]
  obtain ⟨a,b,hab⟩ := cop
  have e : (a : E) * q + b * d = 1 := by exact_mod_cast hab
  rw [← one_mul x, ←e, add_mul, mul_assoc, mul_assoc]
  exact ((isIntegral_intCast _).mul h).add ((isIntegral_intCast _).mul g)

private theorem change_test (γ : E) :
    ∀ᶠ v in degreeOne F, ∀ x : E, IsIntegral ℤ (γ * x) →
      IsIntegral ℤ (x / v.p.val) → IsIntegral ℤ (γ * x / v.p.val) := by
  have : Algebra.IsAlgebraic ℤ E :=
    IsFractionRing.comap_isAlgebraic_iff.mpr (inferInstance : Algebra.IsAlgebraic ℚ E)
  obtain ⟨d,hd,hi⟩ := (Algebra.IsAlgebraic.isAlgebraic (R:=ℤ) γ).exists_integral_multiple
  rw [zsmul_eq_mul] at hi
  filter_upwards [eventually_degreeOne,
    (FinPlace.tendsto_q_cofinite.eventually (eventually_gt_atTop d.natAbs)).degreeOne]
    with v hv lt x hx h
  have ne : (v.p.val : E) ≠ 0 := by exact_mod_cast v.p.property.ne_zero
  refine small_multiplier v.p.property hd (hv ▸ lt) (by rwa [mul_div_cancel₀ _ ne]) ?_
  rw [← mul_div_assoc, ← mul_assoc, mul_div_assoc]
  exact hi.mul h

private theorem house_le {x : E} {r : ℝ} (h : AllNormLe x r) : house x ≤ r := by
  rw [house_eq_sup']
  let r' : NNReal := ⟨r, h.nonneg⟩
  change (Finset.univ.sup' _ _ : NNReal) ≤ r'
  exact Finset.sup'_le _ _ fun σ _ => (h.map σ).norm_le

variable {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal F)}

private theorem realized (h : SolidInk F) (hl : Level X) (hf : X.FinitelyRamified)
    {u : FinPlace E} {R : Rows (AbsGal F) u.Comp} {γ : E} {τ : PEmbedding p u.Comp}
    (hr : R.Realizes X τ γ)
    {β C : ℝ} (hβ : 0 ≤ β)
    (hb : ∀ᶠ v in degreeOne F, ∃ t : E, X.aFrobTrace v = pEmbeddingRes ⟨u,τ⟩ t ∧
      IsIntegral ℤ t ∧ AllNormLe t (C * (v.q : ℝ)^β)) :
    Solid (fun v => IsIntegral ℤ (X.aFrobTrace v / v.p.val)) := by
  let P (v : FinPlace F) (y : 𝓞 E) :=
    (algebraMap E u.Comp (y : E) = R.coeff v.aFrob ∧
    house (y : E) ≤ (v.q : ℝ)^(β+1)) ∧
    (IsIntegral ℤ ((y : E) / v.p.val) ↔ IsIntegral ℤ (X.aFrobTrace v / v.p.val))
  suffices hh : ∀ᶠ v in degreeOne F, ∃ y, P v y by
    let c (v : FinPlace F) := Classical.epsilon (P v)
    have he : ∀ᶠ v in degreeOne F, P v (c v) := hh.mono fun _ => Classical.epsilon_spec
    have ink : Ink R c :=
      ⟨hl.spans hr.coeff, hr.finitelyRamified hf, β+1, by linarith, he.mono fun _ => And.left⟩
    exact (h ink).congr (he.mono fun _ => And.right)
  have big := (tendsto_natCast_atTop_atTop.comp
    (FinPlace.tendsto_q_cofinite (F:=F))).eventually (eventually_ge_atTop (house γ * C))
  filter_upwards [hb,big.degreeOne,change_test γ, change_test γ⁻¹] with v hv ge A B
  obtain ⟨t,ht,it,bt⟩ := hv
  have iy : IsIntegral ℤ (γ*t) := by
    simpa using hr.integral ht (m:=1) (by simpa)
  refine ⟨⟨γ*t,iy⟩, ⟨hr.map_eq ht, ?_⟩, ?_⟩
  · refine (house_mul_le ..).trans
      ((mul_le_mul_of_nonneg_left (house_le bt) (house_nonneg _)).trans ?_)
    have pos : 0 < (v.q : ℝ) := by exact_mod_cast v.q_pos
    rw [← mul_assoc, add_comm, Real.rpow_add pos, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right ge (by positivity)
  · let σ := pEmbeddingRes ⟨u,τ⟩
    have e : X.aFrobTrace v / v.p.val = σ.toIntAlgHom (t / v.p.val) := by
      rw [map_div₀,map_natCast,ht]; rfl
    rw [e,isIntegral_algHom_iff _ σ.toIntAlgHom.injective]
    specialize B (γ*t)
    rw [inv_mul_cancel_left₀ hr.nonzero] at B
    exact ⟨B it,A t iy⟩

public theorem seed (h : SolidInk F) (hl : Level X) (hx : X.TraceOK)
    {E₀ : IntermediateField ℚ (AlgClosure ℚ)} {ι : AlgClosure ℚ →+* QpBar p} {β : ℝ}
    (hb : X.IntegralBound ι E₀ β) :
    Solid (fun v => IsIntegral ℤ (X.aFrobTrace v / v.p.val)) := by
  rcases X.dim.eq_zero_or_pos with z | pos
  · refine ⟨true,Eventually.of_forall (fun _ v _ _ => iff_of_true ?_ rfl)⟩
    change IsIntegral ℤ (X.char v.aFrob / v.p.val)
    rw [(X.iso_zero_iff.mpr z).char,FRep.char_zero]
    simp [isIntegral_zero]
  let E₁ : LField := ⟨E₀,hb.finite⟩
  obtain ⟨C,_,hc⟩ := hb.bound
  obtain ⟨L,hL,real⟩ := ((eventually_ge_atTop E₁).and
    (Rows.eventually_realizes hx.semisimple hx.isContinuous pos ι)).exists
  obtain ⟨⟨u,τ⟩,eq⟩ := pEmbeddingRes_surjective (ι.comp L.emb)
  obtain ⟨R,γ,hr⟩ := real u τ eq
  refine realized h hl hx.finitelyRamified hr hb.nonneg (C:=C) (hc.mono ?_)
  rintro v ⟨x,hx,tr,it,bt⟩
  obtain ⟨t,rfl⟩ := LField.mem_subfield.mp (LField.subfield_le.mpr hL hx)
  exact ⟨t, by rw [eq]; exact tr,
    (isIntegral_algHom_iff L.emb.toIntAlgHom L.emb.toIntAlgHom.injective).mp it,
    (allNormLe_map_iff _).mp bt⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
