module

public import OAI.NumberTheory.Langlands.LatticeModifications.CapsuleBook

public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.WindowLower
import OAI.NumberTheory.Langlands.LatticeModifications.Width

/-!
# Pressure notation at finite indices

Use actual arrays, with fixed anchor tier and fixed budget (conditions
required eventually). Each array measured in a window; viewport
choice is fixed in the statement.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter
open scoped Ac

variable {I : Type*} {X : I → Type*}

/-- Arrays on the exhaustion of anchors. -/
def rolls (U : UFrame I) (mass unit : I → ℝ)
    (tier : ℕ → Set (Σ i, X i)) : Set (∀ i, Finset (X i)) :=
  {a | ∃ n K, ∀ᶠ i in U.f,
    (∀ x ∈ a i, ⟨i,x⟩ ∈ tier n) ∧ (a i).card * mass i ≤ K * unit i}

namespace rolls

variable {U : UFrame I} {mass unit : I → ℝ}
  {t : ℕ → Set (Σ i, X i)}

lemma empty : (fun _ => ∅) ∈ rolls U mass unit t :=
  ⟨0,0,by simp⟩

lemma union [∀ i, DecidableEq (X i)] (ht : Monotone t) (hm : ∀ i, 0 < mass i)
    {a b} (ha : a ∈ rolls U mass unit t) (hb : b ∈ rolls U mass unit t) :
    (fun i => a i ∪ b i) ∈ rolls U mass unit t := by
  obtain ⟨n,c,h⟩ := ha
  obtain ⟨m,d,k⟩ := hb
  refine ⟨max n m,c+d,?_⟩
  filter_upwards [h,k] with i hi hj
  constructor
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    exact ht (le_max_left ..) (hi.1 x hx)
    exact ht (le_max_right ..) (hj.1 x hx)
  · rw [add_mul]
    refine le_trans ?_ (add_le_add hi.2 hj.2)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hm i).le
    exact_mod_cast Finset.card_union_le ..

end rolls

namespace Capsule

open CategoryTheory.Langlands

variable [GenericKit.{0}] {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)] {U : UFrame I}
    (c : Capsule C X)

/-- An array's normalized length for the offer schedule f. -/
def cost (v : Viewport U) (f : (Σ i, X i) → ℝ)
    (a : ∀ i, Finset (X i)) (i : I) : ℝ :=
  rk ((a i).sup fun x => c.item v i x (f ⟨i,x⟩)) / (v.width i * c.unit i)

/-- The length widened to an arbitrary positive width, per unit width (full-height offer). -/
def rate (a : ∀ i, Finset (X i)) (i : I) (h : ℝ) : ℝ :=
  rk ((a i).sup fun x => genRed h (c.cut i x)) / (h * c.unit i)

lemma cost_mono (v : Viewport U) (f : (Σ i, X i) → ℝ) :
    Monotone (c.cost v f) :=
  fun _ _ le i =>
    div_le_div_of_nonneg_right
      (rk_strictMono.monotone (Finset.sup_mono (le i)))
      (mul_pos (v.width_pos i) (c.unit_pos i)).le


lemma cost_div_le_rate (v : Viewport U) (a : ∀ i, Finset (X i)) {h d : ℝ} (hh : 0 < h)
    {i} (ha : v.width i * h ≤ v.W i) (hd : v.width i * h ≤ d) :
    c.cost v (fun _ => h) a i / h ≤ c.rate a i d := by
  unfold cost rate item
  rw [rk_sup_genTail_eq _ _ ha, div_div, mul_right_comm, ← div_div, ← div_div _ d]
  exact div_le_div_of_nonneg_right
    (rk_sup_genRed_div_mono _ _ (mul_pos (v.width_pos _) hh) hd)
    (c.unit_pos _).le

lemma windowLower_of_cost (v : Viewport U) (hw : ∀ i, v.width i = 1)
    {t : ℕ → ∀ i, X i → Prop} {r}
    (h : ∀ δ > 0, ∃ a ∈ rolls U c.mass c.unit (fun n => {x | t n x.1 x.2}),
      ∀ᶠ i in U.f, r - δ ≤ c.cost v (fun _ => 1) a i) :
    c.WindowLower U t r := by
  intro ε he
  obtain ⟨a,⟨n,k,g⟩,q⟩ := h ε he
  refine ⟨n,k,?_⟩
  filter_upwards [g,q,v.wide 1] with i gi qi wi
  let e := (a i).equivFin.symm
  refine ⟨_,fun j => e j, fun j => gi.1 _ (e j).2, gi.2, fun d hd => ?_⟩
  have g : r - ε ≤ c.rate a i d :=
    qi.trans (by
      simpa using c.cost_div_le_rate v a zero_lt_one wi
        (d := d) (by rwa [hw, mul_one]))
  rw [rate, le_div_iff₀ (mul_pos (zero_lt_one.trans_le hd) (c.unit_pos i))] at g
  refine g.trans (rk_strictMono.monotone (Finset.sup_le fun x hx => ?_))
  obtain ⟨j,hj⟩ := e.surjective ⟨x,hx⟩
  have : (e j).val = x := congr_arg Subtype.val hj
  subst x
  exact Finset.le_sup (f := fun j => genRed d (c.cut i (e j))) (Finset.mem_univ j)

end Capsule

end OAI.NumberTheory.Langlands.LatticeModifications
