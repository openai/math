module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Variety
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.NForms
import OAI.NumberTheory.Transcendence.Geo.Affine.LowForms
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HD

/-!
# The de Rham class used with a simplex
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open AlgebraicGeometry CategoryTheory Opposite Geo Effective

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar

variable {n m : ℕ}

namespace Eqns

variable (p : Eqns n m) (r : Fin m)

def top : p.diagram.cell.ι := ⟨n, FaceIdx.top n⟩

def dxWord : DWords Γ(p.space.X, ⊤) :=
  [(Sp.global (p.y r), List.ofFn fun i => Sp.global (p.x i))]

lemma dxWord_deg : (p.dxWord r).Deg n := by simp [dxWord]

/-- Top form y dx₁ ∧ ⋯ ∧ dxₙ. -/
def dx {q : ℤ} (h : q = n) : (NForms.cx p.space).E q :=
  NForms.mk p.space (p.dxWord r) (h ▸ p.dxWord_deg r)

open Classical in
/-- Cochain given by our form at the top face. -/
def form : (p.diagram.cell.coh (NΓ ℚ)).E 0 where
  val i q := if h : i = p.top ∧ q = i.1 then (p.onFace i.2).dx r h.2 else 0
  supp i q h := dite_eq_right (by rintro ⟨_, rfl⟩; exact h (neg_add_cancel _))

lemma form_top :
    (p.form r).val p.top n = (p.onFace (FaceIdx.top n)).dx r rfl :=
  dite_eq_left ⟨rfl, rfl⟩

lemma form_of_ne (i) (h : i ≠ p.top) (q : ℤ) : (p.form r).val i q = 0 :=
  dite_eq_right (fun h' => h h'.1)

lemma smooth_cell (i) : Smooth (p.diagram.cell.X i).π :=
  have := p.diagram_smooth i
  SmoothOfRelativeDimension.smooth i.1 _

lemma form_cycle : (p.diagram.cell.coh (NΓ ℚ)).Cycle (p.form r) := by
  apply Cell.coh_ext'
  intro i q h
  have := p.smooth_cell i
  refine (NΓ_subsingleton_high (i := q) (p.diagram.cell.X i) ?_).elim _ _
  intro x
  rw [(Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp (p.diagram_smooth i)).2 x]
  rw [FaceData.cell_deg] at h
  omega

def fClass : p.diagram.cell.HD 0 :=
  p.diagram.cell.fromForms 0 ((p.diagram.cell.coh (NΓ ℚ)).cl (p.form r))

end Eqns

end OAI.NumberTheory.Transcendence.Rect
