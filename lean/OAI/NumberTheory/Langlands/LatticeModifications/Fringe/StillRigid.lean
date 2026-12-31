module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Still
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Shine
import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus

/-!
# Ratio constancy via paths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space QC CategoryTheory

variable {k : Type} [Field k] {X : Space k}
variable {Y : Space k}

/-- Closed fiber on underlying points over a given k-point. -/
def Solid (f : X ⟶ Y) : Prop :=
  ∀ y : Dot Y,
    ∃ S : Set X.Pt, IsClosed S ∧
      (∀ x : Dot X, spot x ∈ S → f.app x = y) ∧
      ∀ ⦃A⦄ (x : X A) (φ : baseAlg k ⟶ A), f.app x = Y.map φ y → Set.range (point x) ⊆ S

variable {I : Interval (k := k) k} {f : X ⟶ Y}

/-- Any denominator nonvanishing on the fiber trivializes the line along every path. -/
private theorem trivializes (solid : Solid f) (bright : Bright X)
    (y : Dot Y) (L : Line X) (s : L.sheaf.Sec)
    (h : ∀ x : Dot X, f.app x = y → s.eval x ≠ 0)
    (w : Fiber f (Y.map I.ofK y)) :
    ∃ e : L.Frame w.val, e.vec = s.eval w.val := by
  obtain ⟨S, closed, dots, all⟩ := solid y
  have cover (p) : p ∈ Sᶜ ∪ s.nonvanishing := by
    refine bright _ (closed.isOpen_compl.union (s.isOpen_nonvanishing L.isLine.isBundle)) ?_ p
    intro x
    by_cases hx : spot x ∈ S
    · exact Or.inr ((s.point_mem_nonvanishing_bot L.isLine.isBundle x).mpr (h x (dots _ hx)))
    · exact Or.inl hx
  apply (s.away_mem_line w.val).mp
  intro p
  exact (cover _).resolve_left (not_not.mpr (all _ I.ofK w.property (Set.mem_range_self p)))

theorem Still.rigid (still : Still I f) (solid : Solid f) (bright : Bright X)
    (H : Line X) : Rigid H (fun x y => f.app x = f.app y) := by
  intro x y e s hx hy
  have nz := hy _ e
  refine ⟨val s y / val s x, div_ne_zero nz hx, ?_⟩
  intro t
  suffices val t y / val s y = val t x / val s x by
    rw [(div_eq_iff nz).mp this, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm (val t x)]
  let z := f.app x
  refine still z (fun v => val t v.val / val s v.val) ?_ ⟨y,e.symm⟩ ⟨x,rfl⟩
  intro w
  obtain ⟨a,ha⟩ := trivializes solid bright z H s
    (fun v eqv => mt (val_zero _ _).mpr (hy _ eqv.symm)) w
  let d := a.coeff (t.eval w.val)
  have hd : t.eval w.val = d • s.eval w.val := by
    rw [← ha]; exact (a.coeff_smul_vec _).symm
  refine ⟨d, ?_⟩
  intro i
  let v := readFiber I f z w i
  apply Eq.symm
  apply (div_eq_iff (hy _ v.property.symm)).mpr
  show val t v.val = (I.atK i) d * val s v.val
  rw [val, val]
  have step : X.map (I.atK i) w.val = v.val := rfl
  rw [← t.naturality _ step, hd, QC.map_smul', s.naturality, Line.Frame.coeff_smul]

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
