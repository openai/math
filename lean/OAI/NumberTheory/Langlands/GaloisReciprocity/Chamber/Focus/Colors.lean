module

public import OAI.Analysis.Langlands.Scale
public import OAI.NumberTheory.Langlands.UFrame.Real

/-!
# Colors for rounding

To predict B from A with a small list, consider two inputs forced
to have the same color. 'Same-color' is a filter on input pairs;
colorings into moderately many colors cost moderately many list items.
Thus our list comparisons for signals can reason simply about the
difference of a pair of inputs: on same-colored pairs, difference
in A vanishes ⇒ difference in B vanishes.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open Analysis.Langlands

open Filter
variable {I : Type} {U : UFrame I}

/-- Main scale K, slack scale T (color budget). -/
structure Focus (U : UFrame I) where
  K : U.H ℝ
  T : U.H ℝ
  huge : Huge K
  gap : PowerGap K T
  pos : 0 < T

namespace Focus
variable (c : Focus U)

/-- Raw input pair series. -/
abbrev Couple (X : I → Type) := ∀ i, X i × X i

/-- Color data. -/
structure Palette (X : I → Type) where
  Color : I → Type
  [finite : ∀ i, Finite (Color i)]
  mark : ∀ i, X i → Color i
  cost : Moderate c.T (U.cls fun i => (Nat.card (Color i) : ℝ))

attribute [instance] Palette.finite

def agree {X} (p : c.Palette X) (z : Couple X) : Prop :=
  ∀ᶠ i in U.f, p.mark i (z i).1 = p.mark i (z i).2


def same (X : I → Type) : Filter (Couple X) where
  sets s := ∃ p : c.Palette X, ∀ z, c.agree p z → z ∈ s
  univ_sets := by
    refine ⟨⟨fun _ => Unit,fun _ _ => (), ?_⟩, by simp⟩
    simp; exact moderate_one
  sets_of_superset := by
    rintro s t ⟨p,hp⟩ h
    exact ⟨p,fun _ hz => h (hp _ hz)⟩
  inter_sets := by
    rintro s t ⟨p,hp⟩ ⟨q,hq⟩
    have cost : Moderate c.T (U.cls fun i => (Nat.card (p.Color i × q.Color i) : ℝ)) := by
      simp only [Nat.card_prod, Nat.cast_mul]
      exact p.cost.mul q.cost
    refine ⟨⟨fun i => p.Color i × q.Color i,fun i x => (p.mark i x,q.mark i x),cost⟩, ?_⟩
    intro z hz
    exact ⟨hp z (hz.mono fun _ h => (Prod.mk.inj h).1),
      hq z (hz.mono fun _ h => (Prod.mk.inj h).2)⟩

variable {X A B : I → Type}

def Predict (a : ∀ i, X i → A i) (b : ∀ i, X i → B i) : Prop :=
  ∀ᶠ z in c.same X,
    (∀ᶠ i in U.f, a i (z i).1 = a i (z i).2) →
      ∀ᶠ i in U.f, b i (z i).1 = b i (z i).2

lemma list [∀ i, Nonempty (X i)] {a : ∀ i, X i → A i} {b : ∀ i, X i → B i}
    (h : c.Predict a b) :
    ∃ p : c.Palette X, ∀ᶠ i in U.f, ∀ x y,
      p.mark i x = p.mark i y → a i x = a i y → b i x = b i y := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p,?_⟩
  rw [U.eventually_forall]
  intro x
  rw [U.eventually_forall]
  intro y
  rw [Ultrafilter.eventually_imp,Ultrafilter.eventually_imp]
  exact hp (fun i => (x i,y i))

private def bin (t x : ℝ) : Fin (⌊t * (t+t)⌋₊+1) :=
  ⟨min ⌊t * (x+t)⌋₊ ⌊t * (t+t)⌋₊, by omega⟩

private lemma bin_le {t x y} (ht : 0 < t) (hx : |x| ≤ t) (hy : |y| ≤ t)
    (h : bin t x = bin t y) : |x-y| ≤ t⁻¹ := by
  rw [abs_le] at hx hy
  have e := congrArg Fin.val h
  unfold bin at e
  simp only at e
  rw [min_eq_left (Nat.floor_mono <| mul_le_mul_of_nonneg_left (by linarith) ht.le),
      min_eq_left (Nat.floor_mono <| mul_le_mul_of_nonneg_left (by linarith) ht.le)] at e
  rw [← one_div, le_div_iff₀ ht, ← abs_of_pos ht, ← abs_mul, abs_le]
  have ex := Nat.floor_le (mul_nonneg ht.le (show 0 ≤ x+t by linarith))
  have ey := Nat.floor_le (mul_nonneg ht.le (show 0 ≤ y+t by linarith))
  constructor <;> linarith [Nat.lt_floor_add_one (t*(x+t)),Nat.lt_floor_add_one (t*(y+t)),
    congrArg (Nat.cast : ℕ → ℝ) e]


/-- Any moderately sized real signal has negligible difference on same colors. -/
lemma lock (v : ∀ i, X i → ℝ)
    (hv : ∀ x : ∀ i, X i, Moderate c.K (U.cls fun i => v i (x i))) :
    ∀ᶠ z in c.same X, Negligible c.K (U.cls fun i => v i (z i).1 - v i (z i).2) := by
  obtain ⟨t,et⟩ := U.cls_surjective c.T
  have ht : 0 < U.cls t := et.symm ▸ c.pos
  let C i := Fin (⌊t i * (t i+t i)⌋₊+1)
  have cost : Moderate c.T (U.cls fun i => (Nat.card (C i) : ℝ)) := by
    rw [← et]
    refine ((moderate_self.mul (moderate_self.add moderate_self)).add moderate_one).of_le ?_ ?_
    · ultra with i; positivity
    · ultra with i
      simp [C]
      exact Nat.floor_le (by nlinarith [sq_nonneg (t i)])
  refine ⟨⟨C,fun i x => bin (t i) (v i x),cost⟩,fun z hz => ?_⟩
  have le (x : ∀ i, X i) : |U.cls fun i => v i (x i)| ≤ U.cls t :=
    et.symm ▸ ((c.gap.mono_left (hv x).abs).ltO.lt c.pos.le).le
  have nh : Negligible c.K (U.cls t)⁻¹ :=
    (negligible_inv ht.ne').mpr (et.symm ▸ c.gap.not_moderate)
  apply nh.mono
  apply leO_of_abs_le
  rw [abs_of_pos (inv_pos.mpr ht)]
  have hx := le (fun i => (z i).1)
  have hy := le (fun i => (z i).2)
  unfold agree at hz
  ultra [hx,hy,ht,hz] with i hx hy ht he
  exact bin_le ht hx hy he

end Focus
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

