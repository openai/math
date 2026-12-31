module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.TwoTier
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Length

/-!
# Paying several packets of critical clips
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
namespace Process

open Matrix
variable {d : ℕ} {ι κ : Type} {m k : ℕ}

/-- One shortening charged in a whole payment list. -/
def clip (a : ℝ) (D : Sq d ι) (e : Fin k ↪ ι) (j : Fin k) (w : ℝ) :
    Sq d (KeptBy e j) :=
  bump a (D.submatrix Subtype.val Subtype.val)
    ⟨e j, fun _ h => (e.injective h.symm).le⟩ (-w)

def flattened (f : Fin m × Fin k ↪ ι) : Fin (m*k) ↪ ι :=
  finProdFinEquiv.symm.toEmbedding.trans f

lemma flattened_apply (f : Fin m × Fin k ↪ ι) (i j) :
    flattened f (finProdFinEquiv (i,j)) = f (i,j) :=
  congrArg f (finProdFinEquiv.symm_apply_apply _)

def present (f : Fin m × Fin k ↪ ι) (i : Fin m) (x : ι) : Prop :=
  ∀ i' j, x = f (i',j) → i' ≤ i

variable (f : Fin m × Fin k ↪ ι) (i : Fin m) (g : κ ↪ ι)
  (hg : ∀ x, x ∈ Set.range g ↔ present f i x)
include hg in
lemma packet :
    ∃ e : Fin k ↪ κ, ∀ j, g (e j) = f (i,j) := by
  have hr (j) : f (i,j) ∈ Set.range g :=
    (hg _).mpr fun _ _ h => (congrArg Prod.fst (f.injective h.symm)).le
  choose e he using hr
  exact ⟨⟨e, fun a b h => (Prod.mk.inj (f.injective (by rw [← he, ← he, h]))).2⟩, he⟩

private lemma ord (i l : Fin m) (j b : Fin k) :
    finProdFinEquiv (i,j) ≤ finProdFinEquiv (l,b) ↔ i ≤ l ∧ (i = l → j ≤ b) := by
  change j.val + k * i.val ≤ b.val + k * l.val ↔ _
  rcases lt_trichotomy i l with h|rfl|h
  · have := Nat.mul_le_mul_left k (show i.val+1 ≤ l.val from h)
    rw [Nat.mul_succ] at this
    omega
  · omega
  · have := Nat.mul_le_mul_left k (show l.val+1 ≤ i.val from h)
    rw [Nat.mul_succ] at this
    omega

variable {f i g}
include hg in
private lemma equiv {e : Fin k ↪ κ} (he : ∀ j, g (e j) = f (i,j)) (j : Fin k) :
    ∃ p : KeptBy e j ≃ KeptBy (flattened f) (finProdFinEquiv (i,j)),
      ∀ x, (p x).val = g x := by
  let p (x : KeptBy e j) : KeptBy (flattened f) (finProdFinEquiv (i,j)) := ⟨g x, by
    intro t
    obtain ⟨⟨l,b⟩,rfl⟩ := finProdFinEquiv.surjective t
    rw [flattened_apply, ord]
    intro h
    refine ⟨(hg _).mp ⟨x,rfl⟩ l b h, ?_⟩
    rintro rfl
    exact x.property _ (g.injective (h.trans (he _).symm))⟩
  have hp : Function.Injective p :=
    fun _ _ h => Subtype.ext (g.injective (congrArg Subtype.val h))
  refine ⟨Equiv.ofBijective p ⟨hp, ?_⟩, fun _ => rfl⟩
  rintro ⟨x,hx⟩
  have hh (l b) (h : x = f (l,b)) : l ≤ i ∧ (l = i → b ≤ j) :=
    (ord ..).mp (hx _ (by rw [flattened_apply]; exact h))
  obtain ⟨z,rfl⟩ := (hg x).mpr fun _ _ h => (hh _ _ h).1
  exact ⟨⟨z, fun _ h => (hh i _ (by rw [h,he])).2 rfl⟩, rfl⟩

private lemma bump_permute (p : κ ≃ ι) (a : ℝ) (D : Sq d ι) (i : κ) (w : ℝ) :
    (bump a D (p i) w).submatrix p p = bump a (D.submatrix p p) i w := by
  classical
  exact Matrix.ext fun x y => by simp [bump, single]

variable {A : StarSubalgebra ℝ (Mat d)} {a : ℝ} {V : Volume d}
include hg in
lemma clip_packet [Finite ι] [Finite κ] (l : Laws A a V)
    {e : Fin k ↪ κ} (he : ∀ j, g (e j) = f (i,j)) (j : Fin k)
    {D : Sq d ι} (h : Herm A D) (w) :
    V.v (clip a D (flattened f) (finProdFinEquiv (i,j)) w) =
      V.v (clip a (D.submatrix g g) e j w) := by
  obtain ⟨p,hp⟩ := equiv hg he j
  let := Fintype.ofFinite (KeptBy (flattened f) (finProdFinEquiv (i,j)))
  let := Fintype.ofFinite (KeptBy e j)
  rw [clip, ← l.perm p ((h.submatrix _).bump ..), clip]
  let x : KeptBy e j := ⟨e j, fun _ h => (e.injective h.symm).le⟩
  let y : KeptBy (flattened f) (finProdFinEquiv (i,j)) :=
    ⟨_, fun _ h => ((flattened f).injective h.symm).le⟩
  have hxy : p x = y :=
    Subtype.ext ((hp x).trans ((he j).trans (flattened_apply f i j).symm))
  unfold y at hxy
  rw [← hxy, bump_permute, submatrix_submatrix, submatrix_submatrix,
    show Subtype.val ∘ p = g ∘ Subtype.val from funext hp]

open Finset

def due (V : Volume d) (a : ℝ) (D : Sq d ι) (e : Fin k ↪ ι) (w : Fin k → ℝ) : ℝ :=
  ∑ j, (∏ i : Fin k with j < i, w i) * V.v (clip a D e j (w j))

def wage (a : ℝ) (r : Sq d Unit) (m k : ℕ) (j : Fin (m*k)) : ℝ :=
  exitLength a r k (finProdFinEquiv.symm j).2

lemma wage_packet (a) (r : Sq d Unit) (i : Fin m) (j : Fin k) :
    wage a r m k (finProdFinEquiv (i,j)) = exitLength a r k j := by
  rw [wage, Equiv.symm_apply_apply]

lemma scale (V : Volume d) (a : ℝ) {r : Sq d Unit} (hr : Pos r)
    (m) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧
    ∀ {ι : Type} {D : Sq d ι} {k : ℕ} {e : Fin (m*k) ↪ ι} {b : ℝ}, 0 ≤ b →
      (∀ j, k * V.v (clip a D e j (wage a r m k j)) ≤ ε*b) →
      due V a D e (wage a r m k) ≤ η*b := by
  obtain ⟨c,hc,h⟩ := exitLength_bound a (K := {r}) isCompact_singleton (by simpa using hr)
  let B := Real.exp (m*c)
  have hB := Real.exp_pos (m*c)
  change 0 < B at hB
  let ε := η / (m*B + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : m*B * ε + ε = η := by
    rw [← add_one_mul, mul_div_cancel₀ η (by positivity : (m:ℝ)*B + 1 ≠ 0)]
  refine ⟨ε, hε, hε' ▸ le_add_of_nonneg_left (by positivity), ?_⟩
  intro ι D k e b hb hclip
  rcases Nat.eq_zero_or_pos k with hk|hk
  · subst k; simp [due]; positivity
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hcost : (∑ _ : Fin (m*k), B * (ε*b / k)) ≤ η*b := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    rw [mul_assoc, mul_left_comm (k:ℝ), mul_div_cancel₀ _ hk'.ne', ← mul_assoc,
      ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hb
    exact (le_add_of_nonneg_right hε.le).trans hε'.le
  refine le_trans (sum_le_sum ?_) hcost
  intro j _
  have hnon (i) : 0 ≤ wage a r m k i := (exitLength_pos hr a (Fin.isLt _)).le
  refine (mul_le_mul_of_nonneg_left ((le_div_iff₀' hk').mpr (hclip j))
    (prod_nonneg fun i _ => hnon i)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hi (i) : wage a r m k i ≤ Real.exp (c/k) :=
    le_trans (sub_le_iff_le_add.mp ((le_abs_self _).trans
      (h r (Set.mem_singleton _) _ _ (Fin.isLt _)))) (Real.add_one_le_exp _)
  apply le_trans (prod_le_prod₀ (fun i _ => hnon i) (fun i _ => hi i))
  rw [prod_const]
  apply le_trans (pow_le_pow_right₀ (Real.one_le_exp (by positivity))
    ((card_filter_le ..).trans (by simp) : _ ≤ m*k))
  rw [← Real.exp_nat_mul, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ hk'.ne']

end Process
end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
