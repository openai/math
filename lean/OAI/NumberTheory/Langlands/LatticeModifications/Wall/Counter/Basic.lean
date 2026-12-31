module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Param
public import OAI.NumberTheory.Langlands.LatticeModifications.Costs

/-!
# A financial stage for vertical costs

A counter fixes a model and horizontal width classes.
Its scripts use standard vertical coordinates.
For the cone and regularity requirements see other files.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Lab
variable {R : Roster} {S : Shape R}

structure Counter (S : Shape R) (σ : Type) where
  O : Layer S
  M : Farm O
  L : (σ → ℝ) →ₗ[ℝ] EPicR M.special.gd

namespace Counter

variable {σ : Type} (Q : Counter S σ)

def costs := Costs.standard Q.M.param

/-- Label coordinates -/
abbrev ι := σ ⊕ Q.costs.ν

/-- Counter depth monoid (rational) -/
abbrev E := ↥Q.costs.E

@[instance_reducible] def desk [Finite σ] := Q.costs.desk Q.M.gdSp Q.L

def fee : (Q.ι → ℝ) →ₗ[ℝ] VDivR Q.M.param := Q.costs.cost.comp Q.costs.vert

lemma fee_rat (x) : RealCoeff.Rational (Q.fee (qr x)) := Q.costs.rational _

def H : (Q.ι → ℝ) →ₗ[ℝ] EPicR Q.M.special.gd := Q.costs.total Q.M.gdSp Q.L

def paint : ((σ → ℝ) × VDivR Q.M.param) →ₗ[ℝ] (Q.ι → ℝ) :=
  Q.costs.pair.comp (LinearMap.id.prodMap Q.costs.coord)

section
variable {A : Type} [CommRing A]

def width : (Q.ι → A) →ₗ[A] (σ → A) := Q.costs.width

def hor : (σ → A) →ₗ[A] (Q.ι → A) := Q.costs.pair.comp (LinearMap.inl ..)

@[simp] lemma width_hor (x : σ → A) : Q.width (Q.hor x) = x := rfl

end

@[simp] lemma width_qr (x) : Q.width (qr x) = qr (Q.width x) := rfl

@[simp] lemma hor_qr (x) : Q.hor (qr x) = qr (Q.hor x) :=
  funext <| Sum.rec (fun _ => rfl) (fun _ => Rat.cast_zero.symm)

@[simp] lemma width_paint (x) : Q.width (Q.paint x) = x.1 := rfl

lemma fee_paint (h : Q.costs.Full) (x) : Q.fee (Q.paint x) = x.2 := h.cost_coord _

lemma paint_self (h : Q.costs.Full) (x) : Q.paint (Q.width x, Q.fee x) = x :=
  Q.costs.label_ext rfl (h.coord_cost _)

lemma label_ext (h : Q.costs.Full) {x y} (hw : Q.width x = Q.width y)
    (hf : Q.fee x = Q.fee y) : x = y :=
  Q.costs.label_ext hw (h.bijective.1 hf)

lemma label_rat (h : Q.costs.Full) (w : σ → ℚ)
    {D : VDivR Q.M.param} (hd : RealCoeff.Rational D) :
    ∃ x : Q.ι → ℚ, Q.width x = w ∧ Q.fee (qr x) = D :=
  let ⟨d,i⟩ := h.range hd
  ⟨Q.costs.pair (w,d),rfl,i⟩

@[simp] lemma fee_hor (x) : Q.fee (Q.hor x) = 0 := map_zero Q.costs.cost

lemma H_apply (x) : Q.H x = Q.L (Q.width x) - Q.M.cl (Q.fee x) := rfl

@[simp] lemma H_hor (x) : Q.H (Q.hor x) = Q.L x := by simp [H_apply]

/-- Relaxation vector with rational coordinates. -/
def relax : Q.E →+ (Q.ι → ℚ) := Q.costs.vq

@[simp] lemma width_relax (d : Q.E) : Q.width (Q.relax d) = 0 :=
  Q.costs.width_vq d

variable [Finite σ]

lemma v_apply (d : Q.E) : Q.desk.v d = qr (Q.relax d) := rfl

@[simp] lemma width_v (d : Q.E) : Q.width (Q.desk.v d) = 0 := by simp [v_apply]

@[simp] lemma fee_v (d : Q.E) : Q.fee (Q.desk.v d) = -Q.costs.eCost d := by
  simp [v_apply, relax, fee]
  rfl

@[simp] lemma H_v (d : Q.E) : Q.H (Q.desk.v d) = Q.M.cl (Q.costs.eCost d) :=
  Q.costs.total_v _ _ d

@[simp] lemma H_top : Q.H (Q.desk.v Q.desk.top) = 0 :=
  show Q.H (Q.desk.v Q.costs.scalar) = 0 by rw [H_v, Costs.eCost_scalar, Farm.cl_scalar]

end Counter
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
