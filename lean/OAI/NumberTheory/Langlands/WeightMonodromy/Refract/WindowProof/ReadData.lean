module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Public
public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.WindowProof.Diagonal
public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Partition.Panel
import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Entries
import OAI.NumberTheory.Langlands.AbelSbBasic

/-! Reading data and recipe.

We group precision information with horizontal action and tile compatibility. -/

open OAI.NumberTheory.Langlands.WeightMonodromy

attribute [local instance] MT.Bank.Radial.control MT.Bank.Radial.split

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.WindowProof

open EN
open scoped Ac
set_option autoImplicit false

open WeightMonodromy.MT WeightMonodromy.WChip Partition Filter

variable [Env] {p : ℕ} [Fact p.Prime]
  {B : Bank} [B.Radial] {O : Optic B p .base} [O.Radial]
  {A C : Sample p 1} {w : Sweep} {η : ℝ} {N : ℕ} {δ : ℝ}

local notation "S" => B.geo.socket
local notation "E" => B.geo.socket.W.eval η
local notation "T" => Register A w

def rotHom (w : Sweep) (inc : A ≤ C) (n : ℕ) :=
  (rotation A w inc n).toAddMonoidHom

def coefficient (w : Sweep) (inc : A ≤ C) (n : ℕ) (b : Register C w) :=
  (AddMonoidHom.mulLeft b).comp (rotHom w inc n)

variable (O A w η N δ) in
/--
The arrows `v` give, at relevant temperatures, a ring action. In `basis`
decomposition, each index corresponds to a tile and rotation. `tile_rule`:
restricting the tile window by the rotated alphabet inclusion yields
exactly that summand; the pull with a coefficient corresponds to further
push by the action.
-/
structure ReadData where
  alpha : Alphabet A w.d
  pos : 0 < η
  size : 0 < w.m
  span : 0 < w.span
  count : w.J * w.span = w.d
  fit (C : Sample p 1) (r : ℕ) : WFit .base C w.m (tile p w.m w.t η r)
  basis : IsoA (bipro fun _ : Fin w.d => (S).cell (Z p w.m)) ((S).cell T)
  v : Seam p → Mor ((S).cell T) ((S).cell T)
  action (h : ℝ) (hh : h ∈ Set.Icc 0 η) : ActFits v h
  cost (h : ℝ) (hh : h ∈ Set.Icc 0 η) :
    (h - δ * η) * unitSize p w ≤ mass (v ((key p)^N)) h
  tile_rule {C : Sample p 1} (inc : A ≤ C) (i : Fin w.d) :
    let r := i.val % w.span
    let n := i.val - r
    let U := aux O C w.m η (tile p w.m w.t η r)
    ((S).castAt η (rotHom w inc n)).push U =
      ((E).map (bipro.incl _ i ≫ₐ basis.hom)).range ∧
    ∀ x b, represents w C x b →
      U.incl ≫ₐ (S).castAt η (rotHom w inc n) ≫ₐ (E).map (v (toSeam p x)) =
      U.incl ≫ₐ (S).castAt η (coefficient w inc n b)

omit [Env] in
/-- Arithmetic rewriting between a full sweep-period and rotated tiles. -/
private theorem tile_indices {J s d : ℕ} (sp : 0 < s) (hd : J * s = d)
    (P : ℕ → ℕ → Prop) :
    (∀ i : Fin d, P (i.val - i.val % s) (i.val % s)) ↔
    (∀ l : Fin J, ∀ r ∈ Finset.range s, P (l.val * s) r) := by
  constructor
  · intro h l r hr
    rw [Finset.mem_range] at hr
    have hi : r + l.val * s < d :=
      (Nat.add_lt_add_right hr _).trans_le (by
        rw [add_comm, ← Nat.succ_mul, ← hd]
        exact Nat.mul_le_mul_right s l.isLt)
    simpa [Nat.mod_eq_of_lt hr] using h ⟨_, hi⟩
  · intro h i
    have hl : i.val / s < J := (Nat.div_lt_iff_lt_mul sp).mpr (by rw [hd]; exact i.isLt)
    rw [show i.val - i.val % s = i.val / s * s from by
      rw [mul_comm]; have := Nat.mod_add_div i.val s; omega]
    exact h ⟨_, hl⟩ _ (Finset.mem_range.mpr (Nat.mod_lt _ sp))

omit [Env] in
theorem reps (A : Sample p 1) (w : Sweep)
    {ι : Type} [Finite ι] (x : ι → AinfC p) (C₀ : Sample p 1) :
    ∃ (C : Sample p 1), C₀ ≤ C ∧ A ≤ C ∧ ∀ i, ∃ b, represents w C (x i) b := by
  apply Eventually.exists (f := atTop)
  exact (eventually_ge_atTop C₀).and ((eventually_ge_atTop A).and
    (eventually_all.mpr fun i ↦ entry_eventually _ _ _))

private lemma scan_sup_test {G : Geo finiteKit} [Control G] [Split G]
    {U : Type} [Finite U] [AddCommGroup U]
    (h : ℝ) {ι : Type} (s : Finset ι) (f : ι → Sb (G.socket.W.eval h (G.socket.cell U)))
    {D : L} (z : State G D) (y : D → U) :
    Sees (G.socket.scan h U (s.sup f)) z y ↔
      Sees (Em.c G (labOf U) 0) z y ∧ ∀ i ∈ s, Sees (G.socket.scan h U (f i)) z y := by
  classical
  rw [Em.c_zero]
  unfold Sees
  induction s using Finset.induction_on <;>
    simp [*, Socket.scan_bot, Socket.scan_sup, Em.emit_sup]
  tauto

private lemma scan_all {G : Geo finiteKit} [Control G] [Split G]
    {U : Type} [Finite U] [AddCommGroup U]
    (h : ℝ) {ι : Type} [Fintype ι] [Nonempty ι]
    (f : ι → Sb (G.socket.W.eval h (G.socket.cell U)))
    (X : Em G (labOf U)) :
    G.socket.scan h U (Finset.univ.sup f) ≤ X ↔ ∀ i, G.socket.scan h U (f i) ≤ X := by
  change Sees (G.socket.scan h U _) X.state id ↔ _
  rw [scan_sup_test, Em.c_zero]
  simp only [Finset.mem_univ, forall_true_left]
  change (0 ≤ X ∧ ∀ i, _ ≤ X) ↔ _
  exact and_iff_right_of_imp fun h ↦ (G.socket.scan_nonneg ..).trans (h (Classical.ofNonempty))

variable {m k : Type} [Fintype k]

omit [Env] [B.Radial] [O.Radial] in
theorem recipe_unique {inc : A ≤ C} {b : Matrix m k (Register C w)}
    {X Y} (h : Recipe O A w η inc b X) (k : Recipe O A w η inc b Y) : X = Y := by
  obtain ⟨u, p, q⟩ := h
  obtain ⟨u', p', q'⟩ := k
  have e : u = u' := by
    funext l
    refine eq_of_forall_ge_iff fun Z ↦ ?_
    exact (p l Z.state id).trans (p' l Z.state id).symm
  subst u'
  exact eq_of_forall_ge_iff fun Z ↦ (q Z).trans (q' Z).symm

def textMap (w : Sweep) (inc : A ≤ C) (b : k → Register C w) (n : ℕ) :=
  joinLabels (fun j ↦ coefficient w inc n (b j))

namespace ReadData

variable (d : ReadData O A w η N δ)
include d

private lemma panel_info (inc : A ≤ C) :
    WFit .base C w.m (panel p w η) ∧
    aux O C w.m η (panel p w η) =
      (Finset.range w.span).sup fun i ↦ aux O C w.m η (tile p w.m w.t η i) :=
  panel_split w.m w.t η O w.span d.pos.le (by
    refine le_trans ?_ (Sample.width_mono inc)
    dsimp only
    rw [d.alpha.width]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.div_le_self ..)) (logP p).le
  ) (d.fit _)

lemma panel_fit (inc : A ≤ C) : WFit .base C w.m (panel p w η) :=
  (d.panel_info inc).1

/-- One row over the seam acts on a register. The range is exactly
the reading via the panel and rotations: split along the basis on one
side, into tiles on the other; use tile compatibility. -/
private lemma ray_row (inc : A ≤ C) (f : k → Seam p)
    (x : k → AinfC p) (lift : ∀ j, toSeam p (x j) = f j)
    (b : k → Register C w) (rep : ∀ j, represents w C (x j) (b j)) :
    ray (rowTray d.v f) η = Finset.univ.sup fun l : Fin w.J ↦
      ((S).castAt η (textMap w inc b (l.val * w.span))).push
        (aux O C w.m η (panel p w η)) := by
  rw [ray, range_basis (E) d.basis, (d.panel_info inc).2]
  refine eq_of_forall_ge_iff fun V ↦ ?_
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Mor.push_le_iff]
  rw [← tile_indices d.span d.count (fun n r ↦
    aux O C w.m η (tile p w.m w.t η r) ≤ ((S).castAt η (textMap w inc b n)).pull V)]
  refine forall_congr' fun i ↦ ?_
  have h := d.tile_rule inc i
  rw [Mor.range_seq, ← h.1, ← Mor.push_le_iff]
  unfold textMap
  rw [push_rowTray]
  intro j
  rw [← lift j]
  exact h.2 _ _ (rep _)

variable [Fintype m] [DecidableEq m]

/-- Collect into the rotation readings, one product pull per rotation:
the scan of a sum of ranges enforces exactly the conjunction of the
emission conditions. -/
theorem beam_recipe (F : Matrix m k (Seam p)) (x : Matrix m k (AinfC p))
    (lift : ∀ i j, toSeam p (x i j) = F i j)
    (inc : A ≤ C) (b : Matrix m k (Register C w))
    (rep : ∀ i j, represents w C (x i j) (b i j)) :
    Recipe O A w η inc b (beam (tray d.v F) η) := by
  let Y i (l : Fin w.J) :=
    ((S).castAt η (textMap w inc (b i) (l.val * w.span))).push
      (aux O C w.m η (panel p w η))
  let U l := Finset.univ.sup (fun i ↦ Y i l)
  refine ⟨fun l ↦ (S).scan η _ (U l), fun l D z y ↦ ?_, fun X ↦ ?_⟩
  · dsimp only [U]
    rw [scan_sup_test]
    simp only [Finset.mem_univ, forall_true_left]
    refine and_congr_right fun hz ↦ forall_congr' fun i ↦ ?_
    rw [← scan_aux O (d.panel_fit inc) (show TopLE (panel p w η) _ from front_top ..)]
    have eq : (fun a ↦ ∑ j, b i j * rotation A w inc (l.val * w.span) (y a j)) =
        (fun a ↦ textMap w inc (b i) (l.val * w.span) (y a)) := by
      funext a; rw [textMap, joinLabels_apply]; rfl
    rw [eq]
    exact (((S).pulls_scan η (textMap w inc (b i) _) _ (Y i l)).mpr rfl z y).trans
      (and_iff_right hz)
  · have eq : ray (tray d.v F) η = Finset.univ.sup U := by
      rw [ray_tray, ← Finset.sup_comm _ _ Y]
      exact Finset.sup_congr rfl fun i _ ↦ d.ray_row inc (F i) _ (lift i) _ (rep i)
    have hp : 0 < w.J * w.span := by rw [d.count, Sweep.d]; have := d.size; positivity
    have : Nonempty (Fin w.J) := ⟨⟨0, Nat.pos_of_mul_pos_right hp⟩⟩
    rw [beam, eq, scan_all]

theorem reading_eq (F : Matrix m k (Seam p)) :
    reading O A w η F = beam (tray d.v F) η := by
  choose x lift using (show ∀ i j, ∃ x, toSeam p x = F i j from
    fun _ _ ↦ Ideal.Quotient.mk_surjective _)
  let x' := Matrix.of x
  obtain ⟨C, -, inc, y⟩ := reps A w (fun ij : m × k ↦ x ij.1 ij.2) A
  choose b rep using fun i j ↦ y (i,j)
  let b' := Matrix.of b
  refine recipe_unique ?_ (d.beam_recipe F x' lift inc b' rep)
  let P (X) := ∀ (x : Matrix m k (AinfC p)), (∀ i j, toSeam p (x i j) = F i j) →
      ∀ {C : Sample p 1} (inc : A ≤ C) (b : Matrix m k (Register C w)),
        (∀ i j, represents w C (x i j) (b i j)) →
        Recipe O A w η inc b X
  have e : ∃ X, P X := ⟨_, fun x' lift' {_} ↦ d.beam_recipe F x' lift'⟩
  exact Classical.epsilon_spec e x' lift inc b' rep

end ReadData
end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.WindowProof
