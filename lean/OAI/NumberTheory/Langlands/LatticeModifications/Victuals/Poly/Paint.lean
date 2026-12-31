module

public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Tile
import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Meal.Crust

/-!
# Polynomial lift to perfect coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly

open _root_.CategoryTheory AG Space Wall QC
open Link
variable {R : Roster} {S : Shape R} {A : R.Alg}
variable {O : Layer S} {f : Fan S} (w : f.Wrap) (h : (1 : ℕ∞) ≤ O.level)

local notation "X" => w.sailModel O h

open Shape
variable [IsIso (O.space.coreProj R.p)]

def draw (P : Form O.space (Pins S)) : O.space ×ₛ R.meadow S.Rung ⟶ R.line where
  app := fun x =>
    read P ((inv (O.space.coreProj R.p)).app x.1)
      (fun j => x.2 (toRung ⟨j.1.1, j.1.2, j.2⟩))
  naturality := by
    intro A B φ x
    show read P ((inv (O.space.coreProj R.p)).app (O.space.map φ x.1)) _ =
      core.map R.p φ (read P _ _)
    erw [read_map, (inv (O.space.coreProj R.p)).naturality]
    rfl

lemma draw_eq (P : Form O.space (Pins S)) (x : O.space A) (δ : R.meadow S.Rung A) :
    core.proj R.p A ((draw P).app (x,δ)) = read P x (fun j => cell δ j.1 j.2) := by
  have e : O.space.map (core.proj R.p A) ((inv (O.space.coreProj R.p)).app x) = x :=
    congrArg (fun (g : O.space ⟶ O.space) => g.app x) (IsIso.inv_hom_id (O.space.coreProj R.p))
  exact (read_map P ((inv (O.space.coreProj R.p)).app x)
    (fun j => δ (toRung ⟨j.1.1, j.1.2, j.2⟩)) _).trans
    (congrArg (fun y => read P y (fun j => cell δ j.1 j.2)) e)

namespace Tile
variable {B I : Type} {w h}
    {l : Lace (w.sailModel O h).special.gd B I} {b : B} {i : I} {g}
    (t : Tile l b i g)

lemma tug (x : (X).space A) (δ : R.meadow S.Rung A)
    (e : Bridle ((w.sailView O h).app x) δ) :
    core.proj R.p A ((draw t.P).app ((X).map.app x,δ)) =
      (∏ j, e.m j ^ t.n j) * t.value x e.toHarness := by
  refine (draw_eq ..).trans ?_
  refine Eq.trans ?_ (t.ok.scale ((X).map.app x) (teeth e.toHarness) e.m)
  exact congrArg (read t.P _) (funext fun j => e.eqn j.1 j.2)

lemma vanish (x : (X).space A) (δ : R.meadow S.Rung A)
    (e : Bridle ((w.sailView O h).app x) δ) (zero : ∃ j, e.m j = 0) :
    core.proj R.p A ((draw t.P).app ((X).map.app x,δ)) = 0 := by
  obtain ⟨j,hj⟩ := zero
  have h0 : e.m j ^ t.n j = 0 := by rw [hj, zero_pow (t.ok.pos j).ne']
  rw [t.tug x δ e, Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_mul]

lemma pull (V : ValEnv R.k) (x : (X).space V.R) (δ : R.meadow S.Rung V.R)
    (e : Bridle ((w.sailView O h).app x) δ)
    (nz : ∀ j, e.m j ≠ 0) (d : ℝ) :
    let v := ∑ j, g j * V.val (V.ι (e.m j))
    trill V t.rate d (core.proj R.p _ ((draw t.P).app ((X).map.app x,δ))) =
      v + trill V t.rate (d-v) (t.value x e.toHarness) := by
  have pn (s : Finset S.Panel) : (∏ j ∈ s, e.m j ^ t.n j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (nz j))
  have eq (s : Finset S.Panel) : t.rate * V.val (V.ι (∏ j ∈ s, e.m j ^ t.n j)) =
      ∑ j ∈ s, g j * V.val (V.ι (e.m j)) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, map_one, V.val_one, mul_zero, Finset.sum_empty]
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, V.ι_mul,
        V.val_mul (V.ι_eq_zero.not.mpr (pow_ne_zero _ (nz j))) (V.ι_eq_zero.not.mpr (pn s)),
        mul_add, ih, Meal.value_pow _ _ (nz j), ← mul_assoc, t.slope]
  rw [t.tug x δ e, trill.mul_left V (pn _), eq]

end Tile

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly
