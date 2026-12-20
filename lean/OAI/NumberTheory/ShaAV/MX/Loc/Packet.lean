module
public import OAI.NumberTheory.ShaAV.MX.Loc.Rank
public import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
## Localization via multiplication on packets

Here the evaluation matrices are read off from multivariate formal
series at each packet. The multi-indices occurring need only be downward
closed. (The variables will include an extra formal-path variable in
the formal test.)

Moreover the two sides' evaluations come with labels to give a block
decomposition. For each source column we multiply by a function which
acts on packets by multiplication in the power series ring, nearly
the indicator of the complement of the column's label. Applied to
columns of I (source), these multipliers give tiny coefficients (even
at packets where we are unable to approximate, since the original output there
is precisely zero). Applied to columns of the transfer (target), they
approximately pick out the off-block part. This is up to some exceptional
indices.

We will have an ambient space of sections for both families of columns;
dimension counting then shows that the off-block part has low rank,
up to small error.
-/

@[expose] public section
noncomputable section
namespace SAV.MX.Loc

open MvPowerSeries Matrix Finset Classical

/-- Indices for reading packets. -/
structure Rows (ι B σ : Type*) where
  site : ι → B
  idx : ι → σ →₀ ℕ
  down : ∀ i, ∀ a ≤ idx i, ∃ k, site k = site i ∧ idx k = a

namespace Rows

variable {ι B σ : Type*} (q : Rows ι B σ)

private lemma anti [Fintype ι] (i : ι) :
    #(antidiagonal (q.idx i)) ≤ Fintype.card ι := by
  rw [← card_univ]
  apply card_le_card_of_surjOn (fun k => (q.idx k, q.idx i - q.idx k))
  rintro ⟨a,b⟩ hab
  have h : a + b = q.idx i := mem_antidiagonal.mp hab
  obtain ⟨k, _, hk⟩ := q.down i a (by rw [← h]; exact le_self_add)
  refine ⟨k, mem_univ _, ?_⟩
  simp [hk, ← h]

/-- Entry weights, for bookkeeping without an explicit change of basis. -/
def Weights (W : ι → ι → ℝ) : Prop :=
  ∀ i k, q.idx k ≤ q.idx i → ∀ j, W k j ≤ W i j ∧ W j i ≤ W j k

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

private def take (src : B → E →ₗ[ℂ] MvPowerSeries σ ℂ) : E →ₗ[ℂ] (ι → ℂ) :=
  LinearMap.pi fun i => (coeff (q.idx i)).comp (src (q.site i))

private lemma mul_support (src : B → E →ₗ[ℂ] MvPowerSeries σ ℂ)
    (r : E) (j : ι) [DecidableEq ι] (hrs : q.take src r = Pi.single j 1)
    (i : ι) (m : MvPowerSeries σ ℂ) (hne : coeff (q.idx i) (src (q.site i) r * m) ≠ 0) :
    q.site j = q.site i ∧ q.idx j ≤ q.idx i := by
  rw [coeff_mul] at hne
  obtain ⟨p,hp,hp'⟩ := exists_ne_zero_of_sum_ne_zero hne
  have hle : p.1 ≤ q.idx i := by rw [← mem_antidiagonal.mp hp]; exact le_self_add
  obtain ⟨k,hsite,hidx⟩ := q.down _ _ hle
  have h : q.take src r k ≠ 0 := by
    rw [← hsite, ← hidx] at hp'
    exact left_ne_zero_of_mul hp'
  have : k = j := by simpa [hrs, Pi.single_apply] using h
  subst j
  exact ⟨hsite, hidx ▸ hle⟩

variable [Fintype ι] (e : ℂ →+* ℂ)

private lemma mul_bound (src : B → E →ₗ[ℂ] MvPowerSeries σ ℂ)
    (r : E) (i : ι) (m : MvPowerSeries σ ℂ)
    {A δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ k, q.idx k ≤ q.idx i → ‖e (q.take src r k)‖ ≤ A)
    (hm : ∀ k, ‖e (coeff (q.idx k) m)‖ ≤ δ) :
    ‖e (coeff (q.idx i) (src (q.site i) r * m))‖ ≤ A * (Fintype.card ι * δ) := by
  have ha0 : 0 ≤ A := (norm_nonneg _).trans (ha i le_rfl)
  rw [coeff_mul, map_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => A * δ) ?_).trans ?_
  · intro p hp
    rw [map_mul, norm_mul]
    have h₁ : p.1 ≤ q.idx i := by rw [← mem_antidiagonal.mp hp]; exact le_self_add
    have h₂ : p.2 ≤ q.idx i := by rw [← mem_antidiagonal.mp hp]; exact le_add_self
    obtain ⟨k,hsite,hidx⟩ := q.down _ _ h₁
    obtain ⟨l,_,hl⟩ := q.down _ _ h₂
    rw [← hsite, ← hidx, ← hl]
    exact mul_le_mul (ha k (hidx ▸ h₁)) (hm l) (norm_nonneg _) ha0
  · rw [sum_const, nsmul_eq_mul, mul_left_comm _ A]
    gcongr
    exact q.anti i

variable {S : Type*} [DecidableEq S]

/-- The column `f` comes from multiplying column `r` by a function approximating
the indicator of the complement of label `s`. -/
def Cut (δ : ℝ) (src : B → E →ₗ[ℂ] MvPowerSeries σ ℂ)
    (lab : B → S) (ok : B → Prop) (s : S) (r f : E) : Prop :=
  ∀ x, ∃ m, src x f = src x r * m ∧
    (ok x → ∀ k, ‖e (coeff (q.idx k) ((if lab x = s then 0 else 1) - m))‖ ≤ δ)

private lemma cut_bound (src : B → E →ₗ[ℂ] MvPowerSeries σ ℂ) (lab : B → S) (ok : B → Prop)
    (s : S) (r f : E) {δ : ℝ} (hδ : 0 ≤ δ) (hcut : q.Cut e δ src lab ok s r f)
    (i : ι) (hi : ok (q.site i)) {A : ℝ}
    (ha : ∀ k, q.idx k ≤ q.idx i → ‖e (q.take src r k)‖ ≤ A) :
    ‖e ((if lab (q.site i) = s then 0 else q.take src r i) - q.take src f i)‖
       ≤ A * (Fintype.card ι * δ) := by
  obtain ⟨m,hr,hm⟩ := hcut (q.site i)
  have h := q.mul_bound e src r i _ hδ ha (hm hi)
  rw [mul_sub, ← hr, map_sub] at h
  split <;> rename_i hh
  · rw [if_pos hh, mul_zero, map_zero] at h; exact h
  · rw [if_neg hh, mul_one] at h; exact h

variable [DecidableEq ι] [FiniteDimensional ℂ E]

/-- Localization criterion using packet cutoffs. -/
lemma localize
    (V : Matrix ι ι ℂ)
    (W : ι → ι → ℝ) (hw : q.Weights W)
    (hV : ∀ i j, ‖e (V i j)‖ ≤ W i j)
    (src dst : B → E →ₗ[ℂ] MvPowerSeries σ ℂ)
    {ε δ η : ℝ} (hδ : 0 ≤ δ)
    (hdim : (Module.finrank ℂ E : ℝ) ≤ (1 + ε / 2) * Fintype.card ι)
    (herror : (Fintype.card ι + 1 : ℝ) * (Fintype.card ι * δ) ≤ η)
    (left right : B → S) (ok ok' : B → Prop)
    (b : Finset ι) (hb : (#b : ℝ) ≤ ε / 4 * Fintype.card ι)
    (hleft : ∀ i ∉ b, ok (q.site i)) (hright : ∀ i ∉ b, ok' (q.site i))
    (r f : ι → E)
    (hrs : ∀ i j, coeff (q.idx i) (src (q.site i) (r j)) = if i = j then 1 else 0)
    (hrd : ∀ i j, coeff (q.idx i) (dst (q.site i) (r j)) = V i j)
    (hcuts : ∀ j, q.Cut e δ src left ok (left (q.site j)) (r j) (f j))
    (hcutd : ∀ j, q.Cut e δ dst right ok' (left (q.site j)) (r j) (f j)) :
    ∃ F : Matrix ι ι ℂ, (F.rank : ℝ) ≤ ε * Fintype.card ι ∧
      ∀ i j, ‖(if right (q.site i) = left (q.site j) then 0 else e (V i j)) - F i j‖ ≤
        W i j * η := by
  let O := Matrix.of fun i j => if right (q.site i) = left (q.site j) then 0 else V i j
  have hs j : q.take src (r j) = Pi.single j 1 := by
    ext i
    rw [Pi.single_apply]
    exact hrs i j
  have hd j i : q.take dst (r j) i = V i j := hrd i j
  have hsupport j i (hne : q.take src (f j) i ≠ 0) :
      q.site j = q.site i ∧ q.idx j ≤ q.idx i := by
    obtain ⟨m,h,_⟩ := hcuts j (q.site i)
    exact q.mul_support src (r j) j (hs j) i m (by rw [← h]; exact hne)
  have hsrc : ∀ j ∉ b, ∀ i, ‖e (q.take src (f j) i)‖ ≤ Fintype.card ι * δ := by
    intro j hj i
    rcases eq_or_ne (q.take src (f j) i) 0 with h|h
    · rw [h, map_zero, norm_zero]; positivity
    have heq := (hsupport j i h).1
    have hok : ok (q.site i) := heq ▸ hleft j hj
    have cut := q.cut_bound e _ _ _ _ _ _ hδ (hcuts j) i hok (A := 1)
      (fun k _ => by rw [hs, Pi.single_apply]; split <;> simp)
    rwa [if_pos (congrArg left heq.symm), zero_sub, map_neg, norm_neg, one_mul] at cut
  have hdst : ∀ i ∉ b, ∀ j, ‖e (O i j - q.take dst (f j) i)‖ ≤ W i j * (Fintype.card ι * δ) := by
    intro i hi j
    have cut := q.cut_bound e _ _ _ _ _ _ hδ (hcutd j) i (hright i hi) (A := W i j)
      (fun k hk => by rw [hd]; exact (hV ..).trans (hw i k hk j).1)
    rw [hd] at cut
    exact cut
  obtain ⟨F,hr,hF⟩ := approx V (q.take src) (q.take dst)
    (fun j => ⟨r j, hs j, funext (hd j)⟩) O e hdim b hb
    (δ := Fintype.card ι * δ) (by positivity) W hV f hsrc
    (fun j _ k hne i => (hw _ _ (hsupport _ _ hne).2 i).2) hdst
  refine ⟨F,hr,fun i j => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left herror ((norm_nonneg _).trans (hV i j)))
  simpa only [O, of_apply, apply_ite e, map_zero] using hF i j

end Rows
end SAV.MX.Loc
