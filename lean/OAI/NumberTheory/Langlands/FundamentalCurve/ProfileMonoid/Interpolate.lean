module

public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Gate profile interpolation

Local spike bounds imply profiles: additive layering lemma.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

variable {X : Type*} [TopologicalSpace X]

/-- A collection of attainable lower/upper profiles. -/
structure ProfileMonoid (P : (X → ℝ) → (X → ℝ) → Prop) : Prop where
  zero : P 0 0
  mono {f g h i} : P f g → h ≤ f → g ≤ i → P h i
  add {f g h i} : P f g → P h i → P (f + h) (g + i)
  spike {F U : Set X} {s t : ℝ} : IsCompact F → IsOpen U → F ⊆ U →
    0 < s → s < t → P (F.indicator fun _ => s) (U.indicator fun _ => t)

namespace ProfileMonoid

variable {P : (X → ℝ) → (X → ℝ) → Prop} (p : ProfileMonoid P)
include p

private theorem layer {F : Set X} (hF : IsCompact F) {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf' : ∀ x ∉ F, f x ≤ 0) (hg' : ∀ x, 0 ≤ g x)
    (k δ : ℝ) (hk : 0 < k) (hδ : 0 < δ) (n : ℕ)
    (bound : ∀ x ∈ F, f x ≤ n*k)
    (gap : ∀ x ∈ F, max (f x) 0 + (k + n*δ) < g x) :
    P f g := by
  induction n generalizing F f g with
  | zero =>
    refine p.mono p.zero (fun x => ?_) hg'
    by_cases hx : x ∈ F
    · simpa using bound x hx
    exact hf' x hx
  | succ n ih =>
    have k' : 0 < k + δ := add_pos hk hδ
    let U := {x | k + δ < g x}
    have Fsub : F ⊆ U := by
      intro x hx
      have h := gap x hx
      rw [Nat.cast_succ,add_mul,one_mul] at h
      exact show k + δ < g x by
        linarith [le_max_right (f x) 0, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ.le]
    have spike := p.spike hF (isOpen_lt continuous_const hg) Fsub hk (lt_add_of_pos_right k hδ)
    let f' x := max (f x - k) 0
    let g' x := max (g x - (k + δ)) 0
    have rest : P f' g' := by
      apply ih (f := f') (g := g') (F := F ∩ {x | k ≤ f x}) (hF.inter_right (isClosed_le continuous_const hf))
        ((hf.sub continuous_const).max continuous_const)
        ((hg.sub continuous_const).max continuous_const) _ (fun _ => le_max_right ..)
      · intro x hx
        refine max_le ?_ (mul_nonneg (Nat.cast_nonneg n) hk.le)
        rw [sub_le_iff_le_add]
        simpa only [Nat.cast_succ,add_mul,one_mul] using bound x hx.1
      · intro x hx
        refine lt_of_lt_of_le ?_ (le_max_left ..)
        have h : 0 ≤ f x - k := sub_nonneg.mpr hx.2
        have hh := gap x hx.1
        rw [max_eq_left (hk.le.trans (sub_nonneg.mp h)),Nat.cast_succ,add_mul,one_mul] at hh
        dsimp only [f']
        rw [max_eq_left h,max_eq_left h]
        linarith
      · intro x hx
        refine max_le (sub_nonpos.mpr ?_) le_rfl
        by_contra! h
        have a : x ∉ F := fun h' => hx ⟨h',h.le⟩
        exact hk.not_ge (h.le.trans (hf' _ a))
    refine p.mono (p.add rest spike) (fun x => ?_) (fun x => ?_)
    · rw [Pi.add_apply]
      by_cases hx : x ∈ F
      · rw [Set.indicator_of_mem hx]
        exact sub_le_iff_le_add.mp (le_max_left ..)
      rw [Set.indicator_of_notMem hx,add_zero]
      exact (hf' x hx).trans (le_max_right ..)
    · rw [Pi.add_apply]
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]
        change k + δ < g x at hx
        exact le_sub_iff_add_le.mp (max_le le_rfl (sub_nonneg.mpr hx.le))
      rw [Set.indicator_of_notMem hx,add_zero]
      exact max_le (sub_le_self _ k'.le) (hg' x)

theorem interpolate {F : Set X} (hF : IsCompact F) {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf₀ : ∀ x, 0 ≤ f x) (hf' : ∀ x ∉ F, f x = 0) (hg₀ : ∀ x, 0 ≤ g x)
    (gap : ∀ x ∈ F, f x < g x) :
    P f g := by
  rcases F.eq_empty_or_nonempty with h | h
  · exact p.mono p.zero (fun x => (hf' _ (by simp [h])).le) hg₀
  obtain ⟨a,ha,min⟩ := hF.exists_isMinOn h (hg.sub hf).continuousOn
  obtain ⟨k,hk,k2⟩ := exists_between (half_pos (sub_pos.mpr (gap a ha)))
  obtain ⟨b,_,maxf⟩ := hF.exists_isMaxOn h hf.continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt (f b / k)
  have n' : (0:ℝ) < n := (div_nonneg (hf₀ b) hk.le).trans_lt hn
  refine p.layer hF hf hg (fun _ h => (hf' _ h).le) hg₀ k (k/n) hk (div_pos hk n') n
    (fun _ h => (maxf h).trans ((div_lt_iff₀ hk).mp hn).le) ?_
  intro x hx
  rw [max_eq_left (hf₀ x),mul_div_cancel₀ _ n'.ne']
  have : g a - f a ≤ g x - f x := min hx
  linarith

end ProfileMonoid

end OAI.NumberTheory.Langlands.FundamentalCurve
