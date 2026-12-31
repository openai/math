module

public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Tensor
public import OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly.Section
import OAI.NumberTheory.Langlands.AG.QC.Line.PowSec

/-!
# Homogeneous realization in a single slot
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly

open AG _root_.CategoryTheory Space QC

variable {k : Type} [Field k] {X Y : Space k} (f : X ⟶ Y)
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable (H : Slot X)

include p in
lemma slot_form [Infinite k] [ProperDescent k]
    (hy : IsAffine Y) (h : UniversallyClosed f) (sep : Separates f H.t)
    (s : H.line.sheaf.Sec) :
    ∃ r : ℕ, ∃ P : Form Y H.idx, 0 < r ∧ Homogeneous P r ∧
      ∀ {A : CommAlgCat.{0} k} [IsDomain A] (x : X A) (e : H.Frame x),
        read P (f.app x) (H.row x e) = e.coeff (s.eval x) ^ r := by
  obtain ⟨n, P, hP, val⟩ := form f H.t p hy h H.gen sep s
  refine ⟨_, P, pow_pos (Fact.out : p.Prime).pos n, hP, ?_⟩
  intro A _ x e
  let K := CommAlgCat.of k (FractionRing A)
  let φ : A ⟶ K := CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (FractionRing A))
  let y := X.map φ x
  let d := e.map φ (y := y) rfl
  have eq : (fun i => φ (H.row x e i)) = H.row y d :=
    funext fun i => (e.coeff_eval_map _ φ rfl).symm
  have inj : Function.Injective (φ : A → K) := IsFractionRing.injective ..
  apply inj
  rw [read_map, eq, ← f.naturality]
  refine (val (Field.toIsField (FractionRing A)) y d).trans ?_
  rw [show d.coeff _ = _ from e.coeff_eval_map _ φ rfl]
  exact (map_pow φ.hom _ _).symm

omit [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] in
lemma Slot.match_of_parallel {K : CommAlgCat.{0} k} (hk : IsField K)
    {x y : X K} {c : H.idx → K} (hc : c ≠ 0)
    (hx : Parallel H.t x c) (hy : Parallel H.t y c) : H.Match x y := by
  let := hk.toField
  obtain ⟨a, ha⟩ : ∃ a, c a ≠ 0 := by
    by_contra! h
    exact hc (funext h)
  intro e d
  have ex i : c a * H.row x e i = c i * H.row x e a := by
    simpa only [e.coeff_smul, Slot.row] using congrArg e.coeff (hx a i)
  have ey i : c a * H.row y d i = c i * H.row y d a := by
    simpa only [d.coeff_smul, Slot.row] using congrArg d.coeff (hy a i)
  have ne : H.row y d a ≠ 0 := by
    obtain ⟨b, hb⟩ := H.row_ne y d
    intro h
    exact mul_ne_zero ha hb ((ey b).trans (by rw [h, mul_zero]))
  refine ⟨H.row x e a / H.row y d a, fun i => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff ne]
  apply mul_left_cancel₀ ha
  rw [← mul_assoc, ex, mul_left_comm (c a), ey]
  ac_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Victuals.Poly
