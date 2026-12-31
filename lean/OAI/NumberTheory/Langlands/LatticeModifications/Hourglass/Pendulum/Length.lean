module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum.Slots
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Cost
public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum.Bound
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.AcReassociation
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Cost of diagonal blocks; cost reachability. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum

set_option autoImplicit false
open scoped Ac

private theorem length_diag {H : Heart} {ι : Type} [Fintype ι] {A C : ι → H.C}
    (x : BiproData A) (y : BiproData C)
    (f : Mor x.obj y.obj) (g : ∀ i, Mor (A i) (C i))
    (h : ∀ i, x.incl i ≫ₐ f = g i ≫ₐ y.incl i) :
    (len H.C).rk f = ∑ i, (len H.C).rk (g i) := by
  have t : f ≫ₐ y.iso.hom = x.iso.hom ≫ₐ bipro.map g := by
    apply x.ext_out
    intro i
    rw [raₐ% h, y.incl_iso_hom, raₐ% x.incl_iso_hom, bipro.incl_map]
  rw [← Length.rk_seq_monic _ _ y.iso.hom_isIso.monic, t,
      Length.rk_epic_seq _ x.iso.hom_isIso.epic, Length.rk_bipro_map]

variable {B : Bench} {H : Heart} (e : B.Eye H) {X Y Z : B.N}

section

variable {ι : Type} [Fintype ι] {A C : ι → B.N} (x : Slots A X) (y : Slots C Y)

theorem cost_diag (g : ∀ i, B.Arr (A i) (C i)) :
    e.cost (x.diag y g) = ∑ i, e.cost (g i) := by
  simp only [Bench.Eye.cost, div_eq_mul_inv, ← Finset.sum_mul]
  congr 1
  apply length_diag (H := H) (e.view.mapBipro x.data) (e.view.mapBipro y.data)
  intro i
  change e.map (x.incl i) ≫ₐ _ = _ ≫ₐ e.map (y.incl i)
  rw [← Bench.Eye.map_seq, ← Bench.Eye.map_seq, x.incl_diag]

include e x in
theorem rankSlots : B.rank X = ∑ i, B.rank (A i) := by
  have h : x.diag x (fun i => aid (B.F (A i))) = aid _ := by
    exact x.out fun i => by rw [x.incl_diag, Mor.aid_seq, Mor.seq_aid]
  rw [← e.cost_aid X, ← h, cost_diag]
  simp only [Bench.Eye.cost_aid]

include e in
theorem rankBipro (A : ι → B.N) : B.rank (bipro A) = ∑ i, B.rank (A i) :=
  rankSlots e (.std A)

/-- Lower bound by exhibiting compressed inputs, one per output block. -/
theorem reaches (f : B.Arr X Y) (g : ∀ i, B.Arr (A i) (C i))
    (hit : ∀ i, ∃ a : B.Arr (A i) X, a ≫ₐ f = g i ≫ₐ y.incl i) :
    ∑ i, e.cost (g i) ≤ e.cost f := by
  choose a h using hit
  let z := Slots.std A
  have : z.row a ≫ₐ f = z.diag y g :=
    z.out fun i => by rw [raₐ% z.incl_row, z.incl_diag, h]
  rw [← cost_diag e z y g, ← this]
  exact e.cost_seq_le_right ..

end

theorem cost_air (f : B.Arr X Y) (g : B.Arr Y Z) :
    e.cost f + e.cost g ≤ e.cost (f ≫ₐ g) + B.rank Y := by
  have h : B.rank Y = len H.C (e.eval Y) / e.scale := by
    rw [e.len_eval, mul_div_cancel_left₀ _ e.scale_pos.ne']
  simp only [Bench.Eye.cost, Bench.Eye.map_seq, h, ← add_div]
  exact div_le_div_of_nonneg_right ((len H.C).le_rk_seq_add ..) e.scale_pos.le

theorem follows {W : B.N} (f : B.Arr X Y) (g : B.Arr W Z)
    (u : B.Arr X W) (v : B.Arr Y Z)
    (sq : f ≫ₐ v = u ≫ₐ g) {a b : ℝ}
    (la : B.rank X - e.cost u ≤ a) (lb : B.rank Y - e.cost v ≤ b) :
    Tracks (e.cost f) (e.cost g) (B.rank X) (B.rank W) a b := by
  have x := cost_air e f v
  have y := cost_air e u g
  constructor
  · rw [sq] at x
    linarith only [x, lb, e.cost_seq_le_right u g]
  · rw [← sq] at y
    linarith only [y, la, e.cost_seq_le_left f v]

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pendulum
