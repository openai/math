module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Depths
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting
public import OAI.NumberTheory.Langlands.Plaques.Stone

/-!
# Well heights

Paper 4 §40 (force:norm).

The well at a specified classical string and plaque assigns duration of
agreement with that string, capped. Tests include all slots, labels, and
allow changes of marking. Depth parameters are in natural log units.
We use `U` itself on physical sites, and the clopen extension on synthetic
sites.

To descend the well geometrically one imposes:
* Rational, native slopes. Strictness is not needed.
* A compact open subgroup `K` stabilizes the plaque and the box at full
  depth; other elements which stabilize the residue string must not give
  overlapping plaques.

This file fixes definitions, independent even of the construction of the
action on scenes by changes of marking.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open MulOpposite Plaques

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}


/-- Parameters of a well. -/
structure Well (D : Setting R) (C : Scene S F) where
  y : C.Strings
  U : Set D.D
  K : Subgroup R.JAll
  w : S.Depths
  cap : ℝ


namespace Well

variable {D : Setting R} {C : Scene S F} (W : Well D C)

def jac : ℝ :=
  ∏ i, ∏ j, W.w i ((S.profile i).outIdx j) ^ (S.profile i).panelDim j

def mass (vol : Subgroup R.JAll → ℝ) : ℝ :=
  D.plaques.μ W.U / vol W.K

def energy (vol : Subgroup R.JAll → ℝ) (a : ℝ) : ℝ :=
  W.mass vol * W.cap * a^(S.dim+1) / (S.dim+1).factorial / W.jac

variable [SMul R.JAll C.Strings]

/-- Match at depth multiplier s. -/
def Hit (x : C.Strings) (d : D.D) (s : ℝ) : Prop :=
  ∃ j : R.JAll, op j • d ∈ W.U ∧ C.Near (s • W.w) (j⁻¹ • x) W.y

/-- Match for Stone labels. -/
def HitStone (x : C.Strings) (d : D.plaques.Stone) (s : ℝ) : Prop :=
  ∃ j : R.JAll, op j • d ∈ D.plaques.extend W.U ∧ C.Near (s • W.w) (j⁻¹ • x) W.y

def height (x : C.Strings) (d : D.D) : ℝ :=
  sSup (insert 0 {s | s ≤ W.cap ∧ W.Hit x d s})

def stoneHeight (x : C.Strings) (d : D.plaques.Stone) : ℝ :=
  sSup (insert 0 {s | s ≤ W.cap ∧ W.HitStone x d s})

/-- Stabilizer of the residue string, expressed using small native balls. -/
def redStab : Set R.JAll :=
  {j | ∃ s : ℝ, 0 < s ∧ C.Near (.const s) (j • W.y) W.y}

structure Valid : Prop where
  native : W.w.Native
  rat (i j) : ∃ q : ℚ, W.w i j = q
  cap_pos : 0 < W.cap
  cap_rat : ∃ q : ℚ, W.cap = q * Real.log R.p
  large : W.U ∈ D.plaques.large
  compact : IsCompact (W.K : Set R.JAll)
  isOpen : IsOpen (W.K : Set R.JAll)
  fixed : Fixed W.K W.U
  independent : Independent (W.redStab \ W.K) W.U
  stable (j : R.JAll) : j ∈ W.K → C.Near (W.cap • W.w) (j • W.y) W.y

namespace Valid

variable {W : Well D C} (h : W.Valid)
include h

lemma jac_pos : 0 < W.jac :=
  Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ pow_pos ((h.native _).pos _) _

lemma hitStone_diagram (x d s) :
    W.HitStone x (D.plaques.diagram d) s ↔ W.Hit x d s := by
  apply exists_congr
  intro j
  rw [← diagram_smul, ← Set.mem_preimage, D.plaques.diagram_preimage_extend h.large]

lemma stoneHeight_diagram (x d) :
    W.stoneHeight x (D.plaques.diagram d) = W.height x d := by
  unfold stoneHeight height
  simp_rw [h.hitStone_diagram]

lemma depth_mono : Monotone (fun s : ℝ ↦ s • W.w) :=
  fun _ _ hst i k ↦ mul_le_mul_of_nonneg_right hst ((h.native i).pos k).le

lemma hitStone_mono {x d s t} (hst : s ≤ t) : W.HitStone x d t → W.HitStone x d s := by
  rintro ⟨j, hj, hn⟩
  exact ⟨j, hj, hn.mono (h.depth_mono hst)⟩

lemma hit_mono {x d s t} (hst : s ≤ t) : W.Hit x d t → W.Hit x d s := by
  rw [← h.hitStone_diagram, ← h.hitStone_diagram]
  exact h.hitStone_mono hst

private lemma cap_upper (x d) :
    W.cap ∈ upperBounds (insert 0 {s | s ≤ W.cap ∧ W.HitStone x d s}) := by
  rintro _ (rfl | ⟨hs,_⟩)
  exacts [h.cap_pos.le, hs]

lemma stoneHeight_nonneg (x d) : 0 ≤ W.stoneHeight x d :=
  le_csSup ⟨_, h.cap_upper ..⟩ (Set.mem_insert ..)

lemma stoneHeight_le (x d) : W.stoneHeight x d ≤ W.cap :=
  csSup_le (Set.insert_nonempty ..) (fun _ hs ↦ h.cap_upper x d hs)

lemma le_stoneHeight {x d s} (hs : s ≤ W.cap) (e : W.HitStone x d s) :
    s ≤ W.stoneHeight x d :=
  le_csSup ⟨_, h.cap_upper ..⟩ (.inr ⟨hs,e⟩)

lemma hitStone {x d s} (hs : 0 ≤ s) (hlt : s < W.stoneHeight x d) : W.HitStone x d s := by
  obtain ⟨_, rfl | ⟨-,e⟩, lt⟩ := exists_lt_of_lt_csSup (Set.insert_nonempty ..) hlt
  exacts [(lt.not_ge hs).elim, h.hitStone_mono lt.le e]

lemma height_nonneg (x d) : 0 ≤ W.height x d := by
  rw [← h.stoneHeight_diagram]
  exact h.stoneHeight_nonneg ..

lemma height_le (x d) : W.height x d ≤ W.cap := by
  rw [← h.stoneHeight_diagram]
  exact h.stoneHeight_le ..

lemma le_height {x d s} (hs : s ≤ W.cap) (e : W.Hit x d s) : s ≤ W.height x d := by
  rw [← h.stoneHeight_diagram]
  exact h.le_stoneHeight hs ((h.hitStone_diagram ..).2 e)

lemma hit {x d s} (hs : 0 ≤ s) (hlt : s < W.height x d) : W.Hit x d s := by
  rw [← h.stoneHeight_diagram] at hlt
  exact (h.hitStone_diagram ..).1 (h.hitStone hs hlt)

end Valid
end Well
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
