module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Lines
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo.Label

/-!
# Compatible coefficients and harmonics
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open CategoryTheory Sites Forms Via

variable {k : Type} [Field k] [Points k]
variable {ι ν μ : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]

open Pseudo
variable {C : Type} [SmallCategory C] {G : C → Type} [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  {P : Pseudo k C} {i j l : C}

/-- A diagram of harmonic sheaves across a pseudofunctor, with all comparison maps.
Packaged as one family of compatible decorations on all tests. -/
abbrev Songbook (P : Pseudo k C) := Deco.Family P.total

namespace Songbook

variable (U : Songbook P)

abbrev node (i : C) := U.restrict (P.incl i)

omit [Points k] in
/-- This gives a comparison of harmonic presheaves (see
`Forms.Deco.Family.Mapping.pull` and `...compat`). -/
theorem mapping (f : i ⟶ j) : (node U j).Mapping (node U i) (P.map f) := by
  intro X
  have h := U.hom (P.shift f X)
  rw [shift_base] at h
  exact h

variable (L : P.Label G)

/-- Sections with coefficients. -/
abbrev Piece (ρ : FrameRep (G i) ι) := Voices (node U i) (L.T i) ρ

omit [Points k] [∀ i, IsTopologicalGroup (G i)] in
/-- Inflation with no conjugation. -/
def Inflates (f : i ⟶ j) (ρ : FrameRep (G j) ι) (σ : FrameRep (G i) ι) : Prop :=
  ∀ x, σ x = ρ (L.forward f x)

variable {U L} {f : i ⟶ j} {ρ : FrameRep (G j) ι} {σ : FrameRep (G i) ι}
def labMat (L : P.Label G) {X Y : P.total.Test} (ρ : FrameRep (G Y.data.idx) ι)
    (u : X ⟶ Y) : LeafMat X.base.unop ι ι :=
  dropGL ⟨_, ρ.continuous.comp (L.lab u).continuous⟩

omit [Points k] in
theorem lab_apply (L : P.Label G) {X Y : P.total.Test} (ρ : FrameRep (G Y.data.idx) ι)
    (u : X ⟶ Y) (p) : labMat L ρ u p = (ρ (L.lab u p)).val := rfl

def strings (h : Inflates L f ρ σ) :
    StringMap (P.map f) ((L.T j).push ρ) ((L.T i).push σ) where
  value X := labMat L ρ (P.shift f X)
  natural {X Y} a p := by
    rw [lab_apply, lab_apply, L.lab_shift, L.lab_shift]
    change _ * (ρ ((L.T j).trans ((P.map f).map a) p)).val = (σ ((L.T i).trans a p)).val * _
    rw [h, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]
    congr 2
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, L.gauge_natural, mul_inv_cancel_right]

/-- Pullback of harmonic sections, using the label comparison in inverse direction. -/
def play (h : Inflates L f ρ σ) : Piece U L ρ →ₗ[ℂ] Piece U L σ :=
  (strings h).lines (mapping U f)

theorem look_play (h : Inflates L f ρ σ) (x : Piece U L ρ) (X) :
    look X (play h x) = warp (mapping U f X) (labMat L ρ (P.shift f X))
      (look ((P.map f).obj X) x) := rfl
theorem play_arrow (h : Inflates L f ρ σ) (x : Piece U L ρ)
    {X : (P.obj i).Test} {Y : (P.obj j).Test}
    (u : (P.incl i).obj X ⟶ (P.incl j).obj Y) (e : u.idx = f) :
    look X (play h x) = warp (U.hom u) (labMat L ρ u) (look Y x) := by
  obtain ⟨a,rfl⟩ := exists_arr u e
  rw [look_play, ← warp_look x a]
  refine warp.comp _ _ _ (Category.comp_id _) (fun p => ?_) _
  rw [lab_apply, lab_apply, L.lab_shift, L.lab_arr]
  rw [op_id, spaceMap_id, ContinuousMap.id_apply, map_mul]
  rfl
theorem play_id (h : Inflates L (𝟙 j) ρ ρ) (x : Piece U L ρ) :
    play h x = x := by
  refine lines_ext fun X => ?_
  rw [play_arrow h x (𝟙 _) rfl]
  exact warp.id _ (fun p => by rw [lab_apply,L.lab_id,map_one]; rfl)
    (by rw [baseMap_id, unop_id]) _

theorem play_comp {τ : FrameRep (G l) ι} {g : j ⟶ l} {u : i ⟶ l}
    (hf : Inflates L f ρ σ) (hg : Inflates L g τ ρ)
    (hu : Inflates L u τ σ) (e : f ≫ g = u) (x : Piece U L τ) :
    play hf (play hg x) = play hu x := by
  refine lines_ext fun X => ?_
  rw [play_arrow hf _ (P.shift f X) rfl, play_arrow hg _ (P.shift g _) rfl,
    play_arrow hu _ (P.shift f X ≫ P.shift g _) e]
  refine warp.comp _ _ _ (by simp) (fun p => ?_) _
  rw [lab_apply, lab_apply, lab_apply, L.lab_comp, map_mul, hg]
  rfl

theorem small_play [HaveOmega k] (h : Inflates L f ρ σ) {x : ℕ → Piece U L ρ}
    (hx : Lines.Small x) : Lines.Small (fun n => play h (x n)) :=
  (strings h).small_lines (mapping U f) hx
theorem play_via (h : Inflates L f ρ σ) {ρ' : FrameRep (G j) ν} {σ' : FrameRep (G i) ν}
    (h' : Inflates L f ρ' σ') {m} (hm : ρ.Intertwines ρ' m) (hm' : σ.Intertwines σ' m)
    (x : Piece U L ρ) : play h' (via hm x) = via hm' (play h x) := by
  refine lines_ext fun X => ?_
  refine warp.sq ((node U j).dec ((P.map f).obj X)).hom_id (mapping U f X) (mapping U f X)
    ((node U i).dec X).hom_id
    (a := ContinuousMap.const _ m) (m := ContinuousMap.const _ m)
    (b := labMat L ρ' (P.shift f X)) (c := labMat L ρ (P.shift f X))
    rfl (fun p => ?_) (look ((P.map f).obj X) x)
  rw [lab_apply, lab_apply, op_id, spaceMap_id, ContinuousMap.id_apply]
  exact (hm _).symm

end Songbook
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
