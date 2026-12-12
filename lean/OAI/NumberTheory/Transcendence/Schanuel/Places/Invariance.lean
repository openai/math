module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.Extension
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.CompactSelection

/-!
# Translation invariant averaging

Equivariant version of the extension principle for a vertical
abelian action. Just average the solution, using an invariant mean.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

variable {A : Type*} [AddCommMonoid A]

namespace Stationary

def scoreSystem (A : Type*) [AddCommMonoid A] : ThermalPrice.ScoreSystem A A where
  shift := (· + ·)
  base := zero_add
  compose := add_assoc
  score := ⊥
  stable := by
    rintro f (rfl : f = 0) a
    exact rfl
  win := by
    rintro f (rfl : f = 0)
    exact ⟨0, le_rfl⟩

lemma telescope {f : A → ℝ} (c : ℝ) (hf : ∀ a, |f a| ≤ c) (a : A) :
    (scoreSystem A).ScoreApprox (fun b => f (a+b) - f b) := by
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (2*c/ε))
  obtain ⟨hn0,hn⟩ := max_lt_iff.mp hn
  have hn' := (div_lt_iff₀ he).mp hn
  have : NeZero n := ⟨(Nat.cast_pos.mp hn0).ne'⟩
  refine ⟨Fin n, inferInstance, inferInstance, fun i => i.val • a,
    0, rfl, fun x => ?_⟩
  simp only [scoreSystem, ← add_assoc, ← succ_nsmul', Pi.zero_apply,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => f ((i+1) • a + x) - f (i • a + x)),
    Finset.sum_range_sub (fun i => f (i • a + x)), zero_smul, zero_add]
  linarith only [hn', (abs_le.mp (hf (n • a + x))).1, (abs_le.mp (hf x)).2]

lemma positive {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : (scoreSystem A).ScoreApprox f :=
  fun _ he => ⟨Unit, inferInstance, inferInstance, fun _ => 0, 0, rfl,
    fun _ => Finset.sum_nonneg fun _ _ => add_nonneg (h _) he.le⟩

/-- Invariant mean on bounded functions. -/
public theorem invariant (A : Type*) [AddCommMonoid A] :
    ∃ U : (A → ℝ) →ₗ[ℝ] ℝ, U (fun _ => 1) = 1 ∧
      ∀ {f : A → ℝ} (_ : ∃ c, ∀ a, |f a| ≤ c),
      ((∀ a, 0 ≤ f a) → 0 ≤ U f) ∧
      ∀ a, U (fun b => f (a+b)) = U f := by
  let π (_ : A) := Place.arch 1
  have hb {f : A → ℝ} (c : ℝ) (h : ∀ a, |f a| ≤ c) : LogBoundedOn π f :=
    ((ArchLogBounded.const c).comp _).mono_abs h
  obtain ⟨U,hu,hU⟩ := extension π (scoreSystem A).ScoreApprox positive (scoreSystem A).add
    (fun x => ⟨|(Place.arch 1).log x|, positive (fun a => by simp [π])⟩)
    (fun h => by
      obtain ⟨I,_,_,_,g,hg,k⟩ := h (1/2) (by norm_num)
      obtain ⟨x,hx⟩ := (scoreSystem A).win hg
      exact (hx.trans (k x)).not_gt
        (Finset.sum_neg (fun _ _ => by norm_num [π]) Finset.univ_nonempty))
  refine ⟨U, hu, ?_⟩
  rintro f ⟨c,hc⟩
  refine ⟨fun h => hU (hb c hc) (positive h), fun a => ?_⟩
  have le {g : A → ℝ} (hg : ∀ b, |g b| ≤ c) : U g ≤ U (fun b => g (a+b)) := by
    rw [← sub_nonneg, ← mean_sub]
    exact hU ((hb c (fun _ => hg _)).sub (hb c hg)) (telescope c hg a)
  refine (le hc).antisymm' ?_
  simpa only [mean_neg, neg_le_neg_iff] using
    le (g := fun b => -f b) (fun b => by simpa using hc b)

end Stationary

variable {ι : Type*}

/-- Stationary version of `extension`. -/
public theorem stationary_extension (π : ι → Place) (ok : (ι → ℝ) → Prop)
    (positive : ∀ {f}, (∀ i, 0 ≤ f i) → ok f)
    (add : ∀ {f g}, ok f → ok g → ok (fun i => f i + g i))
    (bound : ∀ x : ℂ, ∃ c, ok (fun i => c * (π i).a - |(π i).log x|))
    (consistent : ¬ ok (fun i => -(π i).a))
    (shift : A → ι → ι)
    (vertical : ∀ a i, π (shift a i) = π i)
    (compose : ∀ a b i, shift a (shift b i) = shift (a+b) i)
    (stable : ∀ {f}, ok f → ∀ a, ok (fun i => f (shift a i))) :
    ∃ M : (ι → ℝ) →ₗ[ℝ] ℝ, M (fun i => (π i).a) = 1 ∧
      (∀ {f}, LogBoundedOn π f → ok f → 0 ≤ M f) ∧
      ∀ a {f}, LogBoundedOn π f → M (fun i => f (shift a i)) = M f := by
  obtain ⟨m,hm,mp⟩ := extension π ok positive add bound consistent
  obtain ⟨U,u1,hu⟩ := Stationary.invariant A
  let push := LinearMap.pi fun a => m.comp (LinearMap.funLeft ℝ ℝ (shift a))
  have light {f} (hf : LogBoundedOn π f) (a : A) : LogBoundedOn π (fun i => f (shift a i)) := by
    simpa only [vertical] using hf.comp (shift a)
  have bdd {f} (hf : LogBoundedOn π f) : ∃ c, ∀ a, |push f a| ≤ c := by
    obtain ⟨g,hg,-,hh⟩ := hf.exists_global
    refine ⟨m (fun i => g (π i)), fun a => ?_⟩
    change |m (fun i => f (shift a i))| ≤ _
    refine abs_le'.mpr ⟨?_,?_⟩
    · rw [← sub_nonneg, ← mean_sub]
      exact mp ((hg.comp π).sub (light hf a)) (positive fun i => by
        simpa [vertical] using (abs_le'.mp (hh (shift a i))).1)
    · rw [← mean_neg, ← sub_nonneg, ← mean_sub]
      exact mp ((hg.comp π).sub (light hf a).neg) (positive fun i => by
        simpa only [vertical, sub_nonneg] using (abs_le'.mp (hh (shift a i))).2)
  refine ⟨U.comp push, ?_, fun {f} hf h => ?_, fun a {f} hf => ?_⟩
  · change U (fun a => m (fun i => (π (shift a i)).a)) = 1
    simp only [vertical, hm, u1]
  · exact (hu (bdd hf)).1 (fun a => mp (light hf a) (stable h a))
  · change U (fun b => m (fun i => f (shift a (shift b i)))) = _
    simp only [compose]
    exact (hu (bdd hf)).2 a

end OAI.NumberTheory.Transcendence.Schanuel.Places
