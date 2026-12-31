module

public import OAI.NumberTheory.Langlands.Transverse.Echo
public import OAI.NumberTheory.Langlands.Transverse.Tails
public import OAI.NumberTheory.Langlands.Transverse.Balance
import OAI.NumberTheory.Langlands.Transverse.Echo.StairReturn

/-!
# Simultaneous projection via echo
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

open Filter

namespace Echo

variable (E : Echo r)

lemma iso {X Y : ℕ → C} {X' Y' : E.I → C} (x : E.Frame X X') (y : E.Frame Y Y')
    (h : ∀ᶠ n in atTop, Nonempty (IsoA (X n) (Y n))) :
    ∀ᶠ i in E.u, Nonempty (IsoA (X' i) (Y' i)) := by
  have aux (n : ℕ) (hn : Nonempty (IsoA (X n) (Y n))) :
      ∃ (f : Mor (X n) (Y n)) (g : Mor (Y n) (X n)),
        f ≫ₐ g = aid _ ∧ g ≫ₐ f = aid _ := by
    obtain ⟨e⟩ := hn
    exact ⟨_,_,e.hom_inv,e.inv_hom⟩
  choose! f g h1 h2 using aux
  obtain ⟨f',hf⟩ := E.arrow x y f
  obtain ⟨g',hg⟩ := E.arrow y x g
  filter_upwards [E.equal (E.seq hf hg) (E.ident x) (h.mono h1),
    E.equal (E.seq hg hf) (E.ident y) (h.mono h2)] with i hi hi'
  exact ⟨⟨_,_,hi,hi'⟩⟩

include E

theorem tails (hw : Weighting r) : Tails r := by
  intro A hA
  let R (n : ℕ) (p q : {B // r B = 1}) := Nonempty (IsoA p.val (A n ⊗ₒ q.val))
  have hr (n : ℕ) (q : {B // r B = 1}) : ∃ p, R n p q :=
    ⟨⟨A n ⊗ₒ q.val, by rw [hw.mul,hA,q.property,one_mul]⟩,⟨IsoA.refl _⟩⟩
  choose p hp using backwards R hr ⟨_,hw.unit⟩
  choose B b hB using (fun n => E.battery _ (fun m => (p m n).property))
  have hi (n : ℕ) := E.iso (b n) (E.mul (E.diag (A n)) (b (n+1)))
    ((eventually_gt_atTop n).mono fun m hm => hp m n hm)
  obtain ⟨i,h⟩ := (eventually_countable_forall.mpr fun n => (hB n).and (hi n)).exists
  exact ⟨fun n => B n i, fun n => (h n).1, fun n => (h n).2⟩

theorem strong [ApproxAPI] [QLinear C] (hw : Weighting r)
    (all_sizes : ∀ t : ℝ, 0 ≤ t → ∃ X : C, r X = t) : Strong r :=
  ⟨all_sizes, Stairs.projects (E.stairs hw) (ApproxAPI.approx hw all_sizes)⟩

end Echo
end OAI.NumberTheory.Langlands.Transverse
