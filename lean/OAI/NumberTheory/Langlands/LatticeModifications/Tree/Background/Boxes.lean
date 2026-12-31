module

public import OAI.NumberTheory.Langlands.Probe.Gauge
public import OAI.ArithmeticGeometry.Langlands.Slot
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Unary boxes from projective probing

Allow arbitrary tester families covering a probe line at each
width, and in return controlled at their own width (e.g. summands
of several copies).
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background

open ArithmeticGeometry.Langlands

open CategoryTheory UpperHalfPlane Probe

/-- Cost control of X by Y, as would come from ⌊c⌋ copies. -/
structure Cheaper {C : TriCat.{0}} (Q : Price C) (X Y : C) (c : ℝ) : Prop where
  ge {p} : Q.Ge p Y → Q.Ge p X
  low {p} : Q.Low p Y → Q.Low p X
  mass : Q.mass X ≤ c * Q.mass Y

theorem boxes_of_probe
    {S : Type} {w : S → ℝ} (X : Slot w) (ex : ∀ s, TriCat.Exact (X.Γ s))
    {ι : Type} [Fintype ι] [Subsingleton ι] (i : ι)
    {C : TriCat.{0}} {d : ι → ℕ} {γ : (ι → ℚ) → C ⥤ X.Coef} {V : (ι → ℂ) → Price C}
    (model : View d γ X.Q V)
    {b : Gauge ι}
    (funded : ∀ z ∈ upper, Funded d b γ X.Q (V z) z)
    {F : X.Act ⥤ C}
    (disp : ∀ z : ℍ, (X.P z).Display (V (fun _ => z)) F)
    (tests : ∀ x : ι → ℚ, ∃ s, w s = x i ∧ ∀ A,
      Nonempty ((γ x).obj (F.obj A) ≅ (X.Γ s).obj A))
    (cost : ∀ s, ∃ (x : ι → ℚ) (c : ℝ), w s = x i ∧ 0 < c ∧ ∀ A,
      Cheaper X.Q ((X.Γ s).obj A) ((γ x).obj (F.obj A)) c) :
    ∃ b, X.Boxes (d i) b := by
  classical
  have hi (z : ℍ) : (fun _ : ι => (z : ℂ)) ∈ upper := fun _ => z.2
  have hs (f : ι → ℝ) : ∑ j, f j = f i :=
    Finset.sum_eq_single _ (fun j _ h => (h (Subsingleton.elim _ _)).elim) (by simp)
  have hr (z : ℍ) x :
      right d (fun _ => z) x = d i * Slot.angle z (x i) := hs _
  have hl (z : ℍ) x :
      left d (fun _ => z) x = d i * (1 - Slot.angle z (x i)) := hs _
  choose s width test using tests
  have near (z : ℍ) (x : ℝ) {r δ : ℝ} (h : 0 < r) (h' : 0 < δ) :
      ∀ a ∈ (b.tests (fun _ => z) (fun _ => x) r δ).image s, |w a - x| < r := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
    rw [width]
    exact (funded _ (hi z)).near _ h h' _ ht i
  refine ⟨⟨fun z x => b.recover (fun _ => z) (fun _ => x), fun z x => b.recover_pos _ _⟩,
    ex, ?_, ?_, ?_, ?_, ?_⟩
  · intro z p A a hA
    obtain ⟨x, _, hx, _, h⟩ := cost a
    have g := model.eval_ge (hi z) x ((disp z).ge_iff.mpr hA)
    rw [hr] at g
    rw [hx]
    exact (h _).ge g
  · intro z p A a hA
    obtain ⟨x, _, hx, _, h⟩ := cost a
    have g := model.eval_low (hi z) x ((disp z).low hA)
    rw [hl] at g
    rw [hx]
    exact (h _).low g
  · intro z a
    obtain ⟨x, c, _, hc, h⟩ := cost a
    obtain ⟨D, hD, k⟩ := model.eval_mass (hi z) x
    refine ⟨_, mul_pos hc hD, fun A => ?_⟩
    rw [mul_assoc, ← (disp z).mass]
    exact (h _).mass.trans (mul_le_mul_of_nonneg_left (k _) hc.le)
  · intro z x r δ h h'
    refine ⟨_, near z x h h', ?_⟩
    intro A p e he hA
    have q := (funded _ (hi z)).recover_lower (fun _ => x) h h' (F.obj A) p he
      (fun t ht => (X.Q.mass_iso (X.Q.lower_iso p (test t A).some).some).trans_le
        (hA _ (Finset.mem_image_of_mem s ht)))
    rw [hl, (V _).mass_iso ((disp z).lower _ A).some, (disp z).mass] at q
    exact q
  · intro z x r δ h h'
    refine ⟨_, near z x h h', ?_⟩
    intro A p e he hA
    have q := (funded _ (hi z)).recover_upper (fun _ => x) h h' (F.obj A) p he
      (fun t ht => (X.Q.mass_iso (X.Q.upper_iso p (test t A).some).some).trans_le
        (hA _ (Finset.mem_image_of_mem s ht)))
    rw [hr, (V _).mass_iso ((disp z).upper _ A).some, (disp z).mass] at q
    exact q

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background
