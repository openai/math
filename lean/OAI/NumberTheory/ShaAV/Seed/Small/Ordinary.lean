module

public import OAI.NumberTheory.ShaAV.Seed.Sec
import OAI.NumberTheory.ShaAV.Seed.SecLine
import OAI.NumberTheory.ShaAV.Seed.SecBasic
import OAI.NumberTheory.ShaAV.Seed.Small.FourthPower
import OAI.NumberTheory.ShaAV.Seed.SpanPlain
import OAI.NumberTheory.ShaAV.PV.Basepoint

/-!
# Logarithmic cost on the original variety
-/

public section
noncomputable section

namespace SAV.SeedSmall

open OAI.NumberTheory.ShaFiniteness Real Filter

variable (X : AV)

/-- Apply [2]^* then convert to forms. -/
private def T (i : ℕ) : (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
  (X.geoLM 2 i).comp (LinearMap.funLeft ℂ ℂ ((2 : ℕ) • ·))

private lemma T_mul (i j : ℕ) (f g : X → ℂ) :
    T X (i+j) (f*g) = T X i f * T X j g :=
  X.geo_mul 2 i j (fun x => f ((2 : ℕ) • x)) (fun x => g ((2 : ℕ) • x))

variable [X.Standard]

private lemma T_mem {i : ℕ} {f : X → ℂ} (hf : f ∈ X.forms i) : T X i f ∈ X.forms (4*i) :=
  (X.mem_sec).mp (X.sec_of_form 2 hf)

private lemma eventually_T :
    ∀ᶠ m : ℕ in atTop, X.forms (m+4) ≤ X.forms m * (X.forms 1).map (T X 1) := by
  have hm : (X.forms 1).map (T X 1) ≤ X.forms 4 := by
    rintro _ ⟨f,hf,rfl⟩
    exact T_mem X hf
  have hb (x : X) : ∃ f ∈ (X.forms 1).map (T X 1), f x ≠ 0 := by
    let i := X.lead ((2 : ℕ) • x)
    exact ⟨_, ⟨X.var i,X.var_mem i,rfl⟩, mul_ne_zero
      (pow_ne_zero _ (X.normer_ne_zero _ _)) (X.var_lead_ne _)⟩
  filter_upwards [X.eventually_mul_forms_eq _ hm hb] with m hm
  rw [mul_comm, hm, add_comm]

variable [MetricKit] [X.Algebraic] {F : Amb}

private lemma T_small (d : X.Defined F) {i : ℕ} {a : ℝ} {f : X → ℂ}
    (hf : X.SmallSec 1 i X.act F a f) : X.SmallSec 1 (4*i) X.act F a (T X i f) := by
  let h (x : X) := f ((2 : ℕ) • x)
  refine ⟨?_, fun g hg x => ?_, fun w x => ?_⟩
  · rw [X.sec_one]
    apply T_mem
    rw [← X.sec_one]
    exact hf.mem
  · change X.geo 2 i h (X.act g x) = g (X.geo 2 i h x)
    unfold AV.geo h
    rw [(d hg).normer_act, ← (d hg).act_nsmul, hf.cov g hg, map_mul, map_pow]
  · change X.fee 1 (2^2*i) w (X.geo 2 i h) x ≤ _
    rw [X.fee_geo]
    simpa only [AV.fee, h, AV.meter, one_smul] using hf.bound w ((2 : ℕ) • x)

theorem ordinary (d : X.Defined F) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ,
      X.forms i ≤ Submodule.span ℂ {f | X.SmallSec 1 i X.act F (C * log (i+2)) f} := by
  refine fourthPower X.forms (fun i j => (X.forms_mul i j).le)
    (T X) (T_mul X) (eventually_T X)
    (fun i a => {f | X.SmallSec 1 i X.act F a f})
    (fun i _ _ h _ hf => AV.SmallSec.mono hf h)
    (fun hf hg => AV.SmallSec.mul hf hg)
    (fun hf => T_small X d hf) ?_
  intro i
  haveI := Span.plainAPI
  obtain ⟨A, -, hA⟩ := Span.PlainAPI.plain X
  exact ⟨_, by simpa only [X.sec_one] using (hA F d i).ge⟩

end SAV.SeedSmall
