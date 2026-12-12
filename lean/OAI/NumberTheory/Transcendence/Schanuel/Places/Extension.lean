module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.ProductFormula
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Positive extension of linear functionals

For a family of lower bounds closed under addition and containing the positivity constraints,
feasibility at an order unit suffices for the existence of a linear functional.
-/

public section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

variable {ι : Type*} {π : ι → Place}

private theorem normalized {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : PointedCone ℝ E) (u : E)
    (cofinal : ∀ x, ∃ c : ℝ, c • u + x ∈ K)
    (consistent : ∀ c : ℝ, c • u ∈ K → 0 ≤ c) :
    ∃ M : E →ₗ[ℝ] ℝ, M u = 1 ∧ ∀ x ∈ K, 0 ≤ M x := by
  have hu : u ≠ 0 := by
    intro h
    have h' := consistent (-1) (by rw [h, smul_zero]; exact K.zero_mem)
    exact (neg_neg_of_pos zero_lt_one).not_ge h'
  let f : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton u 1 hu
  have hn (x : f.domain) (hx : (x : E) ∈ K) : 0 ≤ f x := by
    obtain ⟨x, h⟩ := x
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h
    unfold f LinearPMap.mkSpanSingleton
    rw [LinearPMap.mkSpanSingleton'_apply]
    simpa using consistent c hx
  have hd (x) : ∃ y : f.domain, (y : E) + x ∈ K := by
    obtain ⟨c,hc⟩ := cofinal x
    exact ⟨⟨_,Submodule.mem_span_singleton.mpr ⟨c,rfl⟩⟩, hc⟩
  obtain ⟨M, hM, hK⟩ := riesz_extension K f hn hd
  exact ⟨M, (hM ⟨u,Submodule.mem_span_singleton_self _⟩).trans
    (LinearPMap.mkSpanSingleton'_apply_self ..), hK⟩

/--
Suppose we have additive feasibility tests.

* All nonnegative functions pass.
* Absolute logs are bounded against the arch indicator, modulo tests.
* The negative of the arch indicator does not pass.

Then we get a mean nonnegative on passing Light tests.
-/
theorem extension (π : ι → Place) (ok : (ι → ℝ) → Prop)
    (positive : ∀ {f}, (∀ i, 0 ≤ f i) → ok f)
    (add : ∀ {f g}, ok f → ok g → ok (fun i => f i + g i))
    (bound : ∀ x : ℂ, ∃ c, ok (fun i => c * (π i).a - |(π i).log x|))
    (consistent : ¬ ok (fun i => -(π i).a)) :
    ∃ M : (ι → ℝ) →ₗ[ℝ] ℝ, M (fun i => (π i).a) = 1 ∧
      ∀ {f}, LogBoundedOn π f → ok f → 0 ≤ M f := by
  have mono {f g} (hf : ok f) (hfg : ∀ i, f i ≤ g i) : ok g := by
    simpa only [add_sub_cancel] using
      add hf (positive (fun i => sub_nonneg.mpr (hfg i)))
  have times {f} (hf : ok f) (n : ℕ) : ok (fun i => n * f i) := by
    induction n with
    | zero => exact positive (fun i => by simp)
    | succ n ih => simpa only [Nat.cast_succ, add_mul, one_mul] using add ih hf
  let unit i := (π i).a

  have bdd {f} (hf : LogBoundedOn π f) :
      ∃ c, ok (fun i => c * unit i - |f i|) := by
    induction hf with
    | a => exact ⟨1, positive (fun i => by simp [unit, abs_of_nonneg (π i).a_nonneg])⟩
    | log x => exact bound x
    | add _ _ ih jh =>
      obtain ⟨c,hc⟩ := ih
      obtain ⟨d,hd⟩ := jh
      refine ⟨c+d, mono (add hc hd) (fun i => ?_)⟩
      rw [add_mul, sub_add_sub_comm]
      exact sub_le_sub_left (abs_add_le ..) _
    | const_mul c _ ih =>
      obtain ⟨n, hn⟩ := exists_nat_ge |c|
      obtain ⟨d, hd⟩ := ih
      refine ⟨n*d, mono (times hd n) (fun i => ?_)⟩
      rw [mul_sub, ← mul_assoc, abs_mul]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right hn (abs_nonneg _)) _
    | smaller _ h ih =>
      obtain ⟨c,hc⟩ := ih
      exact ⟨c,mono hc (fun i => sub_le_sub_left (h i) _)⟩

  -- Conify: c ≥ 0 arbitrary, c • f is ok up to a fixed additive deficit.
  let L : Submodule ℝ (ι → ℝ) :=
    { carrier := {f | LogBoundedOn π f}
      zero_mem' := LogBoundedOn.zero
      add_mem' := LogBoundedOn.add
      smul_mem' := LogBoundedOn.const_mul }
  let K : PointedCone ℝ L :=
    { carrier := {f | ∃ d, ∀ c, 0 ≤ c → ok (fun i => d * unit i + c * f.val i)}
      zero_mem' := ⟨0, fun _ _ => positive (fun i => by simp)⟩
      add_mem' := by
        rintro f g ⟨d, hd⟩ ⟨e, he⟩
        exact ⟨d+e, fun c hc => mono (add (hd c hc) (he c hc))
          (fun i => by simp only [Submodule.coe_add, Pi.add_apply]; exact (by ring : _ = _).le)⟩
      smul_mem' := by
        rintro a f ⟨d, hd⟩
        exact ⟨d, fun c hc => mono (hd (c*a.val) (mul_nonneg hc a.property))
          (fun i => by rw [mul_assoc]; exact le_rfl)⟩ }

  have mem (f : L) (hf : ok f.val) : f ∈ K := by
    obtain ⟨d,hd⟩ := bdd f.property
    refine ⟨d, fun c hc => mono (add hd (times hf ⌊c⌋₊)) (fun i => ?_)⟩
    have hle := (abs_mul (⌊c⌋₊ - c : ℝ) (f.val i)).le.trans
      (mul_le_of_le_one_left (abs_nonneg _) <| by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hc))]
        linarith only [Nat.lt_floor_add_one c])
    linarith only [(le_abs_self _).trans hle]
  let u : L := ⟨unit, LogBoundedOn.a⟩
  have co (f : L) : ∃ c : ℝ, c • u + f ∈ K := by
    obtain ⟨d,hd⟩ := bdd f.property
    exact ⟨d, mem _ (mono hd (fun i => add_le_add le_rfl (neg_abs_le _)))⟩
  have pc (c : ℝ) (hc : c • u ∈ K) : 0 ≤ c := by
    obtain ⟨d,hd⟩ := hc
    by_contra! h
    obtain ⟨n,hn⟩ := exists_nat_ge ((1+d)/(-c))
    rw [div_le_iff₀ (neg_pos.mpr h)] at hn

    apply consistent
    refine mono (hd n (Nat.cast_nonneg _)) (fun i => ?_)
    change d * unit i + n * (c * unit i) ≤ -unit i
    rw [← mul_assoc, ← add_mul, ← neg_one_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hn]) (π i).a_nonneg

  obtain ⟨m,hmu,hmp⟩ := normalized K u co pc
  obtain ⟨M,hM⟩ := m.exists_extend
  have he (x) : M x.val = m x := DFunLike.congr_fun hM x
  exact ⟨M, (he u).trans hmu, fun {_} hf h =>
    (hmp _ (mem ⟨_,hf⟩ h)).trans_eq (he _).symm⟩

end OAI.NumberTheory.Transcendence.Schanuel.Places
