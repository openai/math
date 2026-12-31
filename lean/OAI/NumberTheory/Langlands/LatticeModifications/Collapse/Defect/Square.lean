module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.DefectTheorem.DefectAPI
import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.Tail

/-!
# The square comparison

Suppose a map A→L from high to low factors through B and through M.
The fibers for A→B→L satisfy phase bounds; M is approximated from the
two sides. Then any mass-bounded charge has similar values on B and M.
Proof by comparing the resulting two partitions of the fiber of A→L.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Defect

open CategoryTheory Limits
open scoped ZeroObject

variable {C : TriCat.{0}} {A B L M : C}

@[expose] public section

structure Measured (p : Price C) (r : C → ℂ) (K : ℝ) : Prop where
  charge : IsCharge r
  nonneg : 0 ≤ K
  bound (X) : ‖r X‖ ≤ K * p.mass X

def Partition (p : Price C) (b : ℝ) (f : A ⟶ B) (g : B ⟶ L) : Prop :=
  (∃ (U : C) (i : U ⟶ A), C.tri i f ∧ p.High (b - 0.52) U) ∧
  (∃ (V : C) (j : V ⟶ B), C.tri j g ∧ p.Low (b - 0.48) V)

def Buffer (p : Price C) (b : ℝ) (f : A ⟶ M) (g : M ⟶ L) (δ : ℝ) : Prop :=
  (∃ (D : C) (s : D ⟶ A), p.High (b - 0.18) D ∧ p.cost (s ≫ f) ≤ δ) ∧
  (∃ (E : C) (t : L ⟶ E), p.Low (b + 0.18) E ∧ p.cost (g ≫ t) ≤ δ)

end

variable {p : Price C} {b δ : ℝ}

private lemma tc : tailConst 0.1 = 10 := by norm_num [tailConst]

private lemma buffer_left {W} {h : W ⟶ A} {j : A ⟶ M} {k : M ⟶ L}
    (buf : Buffer p b j k δ) (a : p.High (b - 0.18) A) (t : C.tri h j) :
    p.mass (p.lower (b - 0.32) W) ≤ 10 * δ := by
  obtain ⟨D, s, d, cost⟩ := buf.1
  obtain ⟨R, _, v⟩ := C.fiber s
  obtain ⟨S, _, w⟩ := C.fiber (s ≫ j)
  obtain ⟨T, st⟩ := C.exists_susp R
  have ht := p.high_right (v.ext.rot st) a d (by linarith)
  rw [p.cost_eq' w] at cost
  refine (p.mass_lower_triangle _ (by norm_num : (0:ℝ) < 0.1)
    ((v.coct_ext t w).rot st)).trans ?_
  rw [p.mass_of_isZero (p.lower_zero (p.high_mono ht (show b - 0.32 + 0.1 ≤ _ by linarith))),
      add_zero, tc]
  gcongr
  exact (p.mass_lower_le ..).trans cost

private lemma buffer_right {W} {j : A ⟶ M} {h : W ⟶ M} {k : M ⟶ L}
    (buf : Buffer p b j k δ) (l : p.Low (b + 0.18) L) (t : C.tri h k) :
    p.tailUp (b - 0.7) W ≤ 2 * δ := by
  obtain ⟨E, s, e, cost⟩ := buf.2
  obtain ⟨R, _, v⟩ := C.fiber s
  obtain ⟨S, _, w⟩ := C.fiber (k ≫ s)
  obtain ⟨T, st⟩ := C.exists_loop R
  have ht : p.Low (b - 0.7) T := p.low_shift st (p.low_left v.ext l e (by linarith)) (by linarith)
  rw [p.cost_eq' w] at cost
  refine (p.tailUp_triangle _ ((t.coct_ext v w).rot' st)).trans ?_
  rw [p.tailUp_low ht, zero_add]
  linarith [p.tailUp_le (b - 0.7) S]

variable {r : C → ℂ} {K : ℝ} (hr : Measured p r K)
include hr

private lemma overlay {U V Z U' V' : C}
    (t : C.ext U Z V) (u : p.High (b - 0.52) U) (v : p.Low (b - 0.48) V)
    (t' : C.ext U' Z V') (u' : p.mass (p.lower (b - 0.32) U') ≤ 10 * δ)
    (v' : p.tailUp (b - 0.7) V' ≤ 2 * δ) :
    ‖r U - r U'‖ ≤ 120 * K * δ := by
  let H := p.upper (b - 0.32) U'
  let D := p.lower (b - 0.32) U'
  obtain ⟨f, g, t⟩ := t
  obtain ⟨j, k, t'⟩ := t'
  obtain ⟨a, c, cut⟩ : C.ext H U' D := (p.cut _ _).ext
  have h := p.upper_high (b - 0.32) U'
  obtain ⟨i, hi⟩ := t.lift (k := a ≫ j) (p.orth h (p.low_mono v (by linarith)) _)
  obtain ⟨X, _, x⟩ := C.cone i
  obtain ⟨Y, _, y⟩ := C.cone (i ≫ f)
  have XY := x.oct_ext t y
  rw [hi] at y
  have DY := cut.oct_ext t' y
  change p.mass D ≤ _ at u'
  have hd : 0 ≤ δ := by linarith [p.mass_nonneg D]
  have tx : p.tailUp (b - 0.7) X ≤ 2 * (11 * δ) := by
    obtain ⟨W, w⟩ := C.exists_loop V
    have hw : p.Low (b - 0.7) W := p.low_shift w v (by linarith)
    refine (p.tailUp_triangle _ (XY.rot' w)).trans ?_
    rw [p.tailUp_low hw, zero_add]
    linarith [p.tailUp_triangle (b - 0.7) DY, p.tailUp_le (b - 0.7) D]
  have mx : p.mass X ≤ 10 * (11 * δ) := by
    rw [← tc]
    refine tailConst_bound (by norm_num) (by positivity) fun d d0 d1 d2 => le_trans ?_ tx
    have hx := p.high_right x.ext u h (by linarith)
    exact p.tailUp_large d0 d2 (p.high_ge (p.high_mono hx (by linarith)))
  rw [hr.charge x.ext, hr.charge cut.ext, add_sub_add_left_eq_sub]
  refine (norm_sub_le ..).trans ((add_le_add (hr.bound X) (hr.bound D)).trans ?_)
  calc
    _ ≤ K * (10 * (11 * δ)) + K * (10 * δ) :=
      add_le_add (mul_le_mul_of_nonneg_left mx hr.nonneg) (mul_le_mul_of_nonneg_left u' hr.nonneg)
    _ = _ := by ring

public lemma square {f : A ⟶ B} {g : B ⟶ L} {j : A ⟶ M} {k : M ⟶ L}
    (a : p.High (b - 0.18) A) (l : p.Low (b + 0.18) L)
    (eq : f ≫ g = j ≫ k) (part : Partition p b f g) (buf : Buffer p b j k δ) :
    ‖r B - r M‖ ≤ 120 * K * δ := by
  obtain ⟨U, _, s, u⟩ := part.1
  obtain ⟨V, _, t, v⟩ := part.2
  obtain ⟨U', _, s'⟩ := C.fiber j
  obtain ⟨V', _, t'⟩ := C.fiber k
  obtain ⟨Z, _, z⟩ := C.fiber (f ≫ g)
  have e := s.coct_ext t z
  rw [eq] at z
  have e' := s'.coct_ext t' z
  have same : r B - r M = r U' - r U := by
    linear_combination (hr.charge s'.ext) - (hr.charge s.ext)
  rw [same, norm_sub_rev]
  exact overlay hr e u v e' (buffer_left buf a s') (buffer_right buf l t')

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Defect
