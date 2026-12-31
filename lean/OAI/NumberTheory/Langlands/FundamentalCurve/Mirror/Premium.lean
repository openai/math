module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Harvest
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Credit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Glass

/-! Harvest using a premium per grade. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle Tray Harvest
open scoped Ac
set_option autoImplicit false

variable {κ J K : Type} [Fintype κ] [LinearOrder κ] [Fintype J] [Fintype K]
variable {C : Ac.{0}} [Abel C] [Measured C] {X Y : C}

variable (g : Grading X Y κ)

omit [Measured C] in
lemma telescope (f : Sb X → ℝ) :
    ∑ k, (f (g.cut k).dom - f (g.cut k).ker) = f ⊤ - f ⊥ := by
  rw [eq_sub_iff_add_eq,←g.total]
  apply sum_inc_sup
  intro k; dsimp
  rw [←g.ker,sub_add_cancel,sup_eq_left.mpr (g.cut k).ker_le_dom]

lemma rel_gap (R : RelA X Y) (A : Sb X) :
    gap (R.dom ⊓ A) R.ker ≤ rk (R.push A) := by
  rw [gap,inf_comm _ R.ker,←inf_assoc,inf_eq_left.mpr R.ker_le_dom]
  simp only [Sb.rk_eq]
  linarith [R.len_push (len C) A, show 0 ≤ (len C).sb R.mulVal from (len C).nonneg _]


def Fringe : Sb X → Prop := fun A => ∃ k, A = (g.cut k).ker ∨ A = (g.cut k).dom

variable {T : Tape P X} {D : Sb X → EReal} {d : ℤ}

lemma Credit.gain_le (k) (h : Credit T D (Fringe g) d)
    {e : J → P} (m : K → J) (ht : Function.Injective (red ∘ e ∘ m))
    {r} (b : Premium g D k ((Fintype.card K:ℝ) - d) r) :
    h.tab (g.cut k).dom - h.tab (g.cut k).ker ≤ gain g (sample T e) k m + r := by
  let R := (grade g J).cut k ≫ᵣ (sel Y m).asRel
  have he : rk (R.push (sample T e)) = gain g (sample T e) k m := by
    simp [R,gain,RelA.seq_push]
  rw [← he]
  refine le_trans ?_ (add_le_add_left (rel_gap R _) r)
  refine h.earn (g.cut k).ker_le_dom b.1 ⟨k,.inl rfl⟩ ⟨k,.inr rfl⟩ m ht b.2
    (Col.copies J X) ?_ ?_
  · intro x hx hx'
    choose y hy using show ∀ j, ∃ z, g.cut k (row X j x) z from hx'
    exact ⟨⟨_,arr y, (cut ..).mpr (fun j => by rw [row_arr]; exact hy j), rfl⟩,hx⟩
  · rintro x _ ⟨y,hxy,hy⟩ i
    change sel Y m y = 0 at hy
    have u := (cut ..).mp hxy (m i)
    rw [← row_sel (x:=y),hy,Mor.map_zero] at u
    exact u


/-- With sample cost exactly or below budget d×volume, deviations of
per-grade sizes are controlled by premium and expected w. -/
lemma Credit.harvest (h : Credit T D (Fringe g) d)
    {e : J → P} {K : κ → Type} [∀ k, Fintype (K k)]
    (m : ∀ k, K k → J) (ht : ∀ k, Function.Injective (red ∘ e ∘ m k))
    {r w : κ → ℝ} (b : ∀ k, Premium g D k (w k) (r k))
    (hw : ∀ k, (Fintype.card (K k):ℝ) = d + w k)
    (hc : rk (sample T e) ≤ d * len C X) :
    d * len C X ≤ (∑ k, gain g (sample T e) k (m k)) + ∑ k, r k ∧
    (∑ k, |rk (((grade g J).cut k).push (sample T e)) -
      (d + w k) * rk (g.split.block k)|) ≤
      2*(∑ k, r k) + ∑ k, w k * rk (g.split.block k) := by
  have low : d * len C X ≤ (∑ k, gain g (sample T e) k (m k)) + ∑ k, r k := by
    rw [← h.top,←sub_zero (h.tab ⊤),←h.bot,←telescope g,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => h.gain_le g k (m k) (ht k) (by simpa [hw] using b k)
  refine ⟨low,?_⟩
  have aux (a b c : ℝ) (h : c ≤ a) (k : c ≤ b) : |a - b| ≤ a + b - 2*c := by
    rw [abs_le]; constructor <;> linarith

  refine (Finset.sum_le_sum fun k _ => aux _ _ _ (Harvest.gain_le _ _ _ (m k))
    (by rw [←hw]; apply gain_cap)).trans ?_
  have n : ∑ k, rk (g.split.block k) = len C X :=
    (g.split.len_eq (len C)).symm.trans (g.len_eq _)
  have n' : ∑ k, rk (((grade g J).cut k).push (sample T e)) = rk (sample T e) :=
    (grade g J).len_sum (len C) _
  simp only [add_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.mul_sum,n,n']
  linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
