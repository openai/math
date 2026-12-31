module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Root
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneAct
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.CrossNear
public import OAI.NumberTheory.Langlands.Plaques.Stone

/-!
# A plaque well at a residual center

Reusing the parameters of `Well.PressureBasic`, but here only the special case
needed for the shallow method. This is also more direct for varying scenes
and walls.
* The center is given as a residue string y. Test agreement by directly
  comparing with the extension of y to the field.
* We use plaques invariant under the full residue stabilizer. Thus mass
  compares Haar volumes directly, without subgroup factors.
* Widths (speeds) need only satisfy weak native inequalities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Plaques MulOpposite

variable {R : Roster} {F : FieldOver R.toGround} {S : Shape R}

namespace Shape
abbrev Coast (S : Shape R) :=
  (i : R.I) → (Tags.rational R.p (S.profile i) R.σ R.k).String

namespace Coast

def radio (y : S.Coast) (F : FieldOver R.toGround) :
    (Scene.residual S F).Strings :=
  fun i ↦ F.radio (y i)

def traj (y : S.Coast) (j : R.JAll) : S.Coast :=
  fun i ↦ R.toGround.traj (j i) (y i)

def stab (y : S.Coast) : Subgroup R.JAll where
  carrier := {j | ∀ i, j i ∈ R.toGround.radioStab (y i)}
  one_mem' _ := one_mem _
  mul_mem' h k i := mul_mem (h i) (k i)
  inv_mem' h i := inv_mem (h i)

lemma mem_stab (y : S.Coast) (j : R.JAll) :
    j ∈ y.stab ↔ y.traj j = y :=
  ⟨fun h ↦ funext h, fun e i ↦ congrFun e i⟩

lemma radio_traj (y : S.Coast) (F : FieldOver R.toGround) (j : R.JAll) :
    (y.traj j).radio F = j • y.radio F := funext fun _ ↦ F.radio_traj ..

def Apart (y y' : S.Coast) : Prop := ∀ j, y.traj j ≠ y'

end Coast

namespace Depths
def jacobian (w : S.Depths) : ℝ :=
  ∏ i, ∏ j, w i ((S.profile i).outIdx j) ^ (S.profile i).panelDim j

lemma Native.jacobian_pos {w : S.Depths} (h : w.Native) : 0 < w.jacobian :=
  Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ pow_pos ((h _).pos _) _

end Depths
end Shape

structure Basin (D : Setting R) (S : Shape R) where
  y : S.Coast
  w : S.Depths
  cap : ℝ
  U : Set D.D

namespace Basin
variable {D : Setting R} (b : Basin D S)

structure Valid : Prop where
  native : b.w.Native
  rat (i j) : ∃ q : ℚ, b.w i j = q
  cap_pos : 0 < b.cap
  cap_rat : ∃ q : ℚ, b.cap = q * Real.log R.p
  large : b.U ∈ D.plaques.large
  fixed : Fixed b.y.stab b.U

def Mild (r : ℝ) : Prop := b.cap • b.w ≤ .const r

variable {C : Scene S F}

def Hit (x : C.Strings) (d : D.D) (s : ℝ) : Prop :=
  ∃ j : R.JAll, op j • d ∈ b.U ∧ Scene.CrossNear (s • b.w) (j⁻¹ • x) (b.y.radio F)

def HitStone (x : C.Strings) (d : D.plaques.Stone) (s : ℝ) : Prop :=
  ∃ j : R.JAll, op j • d ∈ D.plaques.extend b.U ∧
    Scene.CrossNear (s • b.w) (j⁻¹ • x) (b.y.radio F)

def height (x : C.Strings) (d : D.D) : ℝ :=
  sSup (insert 0 {s | s ≤ b.cap ∧ b.Hit x d s})

def stoneHeight (x : C.Strings) (d : D.plaques.Stone) : ℝ :=
  sSup (insert 0 {s | s ≤ b.cap ∧ b.HitStone x d s})

section Cost
variable (μ : Set D.D → ℝ)
def mass (vol : Subgroup R.JAll → ℝ) : ℝ :=
  μ b.U / vol b.y.stab

def energy (vol : Subgroup R.JAll → ℝ) (a : ℝ) : ℝ :=
  b.mass μ vol * b.cap * a ^ (S.dim + 1) / (S.dim + 1).factorial / b.w.jacobian

def rank (vol : Subgroup R.JAll → ℝ) (a : ℝ) : ℝ :=
  b.mass μ vol * a ^ S.dim / S.dim.factorial / b.w.jacobian

end Cost

namespace Valid
variable {b : Basin D S} (h : b.Valid)
include h

lemma hitStone_diagram (x : C.Strings) (d s) :
    b.HitStone x (D.plaques.diagram d) s ↔ b.Hit x d s := by
  apply exists_congr
  intro j
  rw [← diagram_smul, ← Set.mem_preimage, D.plaques.diagram_preimage_extend h.large]

lemma stoneHeight_diagram (x : C.Strings) (d) :
    b.stoneHeight x (D.plaques.diagram d) = b.height x d := by
  unfold stoneHeight height
  simp_rw [h.hitStone_diagram]

lemma depth_mono : Monotone (fun s : ℝ ↦ s • b.w) :=
  fun _ _ hst i k ↦ mul_le_mul_of_nonneg_right hst ((h.native i).pos k).le

lemma hitStone_mono {x : C.Strings} {d s t} (hst : s ≤ t) : b.HitStone x d t → b.HitStone x d s := by
  rintro ⟨j, hj, hn⟩
  exact ⟨j, hj, hn.mono (h.depth_mono hst)⟩

lemma hit_mono {x : C.Strings} {d s t} (hst : s ≤ t) : b.Hit x d t → b.Hit x d s := by
  rw [← h.hitStone_diagram, ← h.hitStone_diagram]
  exact h.hitStone_mono hst

private lemma cap_upper (x : C.Strings) (d) :
    b.cap ∈ upperBounds (insert 0 {s | s ≤ b.cap ∧ b.HitStone x d s}) := by
  rintro _ (rfl | ⟨hs,_⟩)
  exacts [h.cap_pos.le, hs]

lemma stoneHeight_nonneg (x : C.Strings) (d) : 0 ≤ b.stoneHeight x d :=
  le_csSup ⟨_, h.cap_upper ..⟩ (Set.mem_insert ..)

lemma stoneHeight_le (x : C.Strings) (d) : b.stoneHeight x d ≤ b.cap :=
  csSup_le (Set.insert_nonempty ..) (fun _ hs ↦ h.cap_upper x d hs)

lemma le_stoneHeight {x : C.Strings} {d s} (hs : s ≤ b.cap) (e : b.HitStone x d s) :
    s ≤ b.stoneHeight x d :=
  le_csSup ⟨_, h.cap_upper ..⟩ (.inr ⟨hs,e⟩)

lemma hitStone {x : C.Strings} {d s} (hs : 0 ≤ s) (hlt : s < b.stoneHeight x d) : b.HitStone x d s := by
  obtain ⟨_, rfl | ⟨-,e⟩, lt⟩ := exists_lt_of_lt_csSup (Set.insert_nonempty ..) hlt
  exacts [(lt.not_ge hs).elim, h.hitStone_mono lt.le e]

lemma height_nonneg (x : C.Strings) (d) : 0 ≤ b.height x d := by
  rw [← h.stoneHeight_diagram]
  exact h.stoneHeight_nonneg ..

lemma height_le (x : C.Strings) (d) : b.height x d ≤ b.cap := by
  rw [← h.stoneHeight_diagram]
  exact h.stoneHeight_le ..

lemma le_height {x : C.Strings} {d s} (hs : s ≤ b.cap) (e : b.Hit x d s) : s ≤ b.height x d := by
  rw [← h.stoneHeight_diagram]
  exact h.le_stoneHeight hs ((h.hitStone_diagram ..).2 e)

lemma hit {x : C.Strings} {d s} (hs : 0 ≤ s) (hlt : s < b.height x d) : b.Hit x d s := by
  rw [← h.stoneHeight_diagram] at hlt
  exact (h.hitStone_diagram ..).1 (h.hitStone hs hlt)

end Valid

end Basin
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
