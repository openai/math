module

public import OAI.NumberTheory.Transcendence.Geo.Katz.CellCx
public import OAI.NumberTheory.Transcendence.Geo.Katz.CoeffJet
public import OAI.NumberTheory.Transcendence.Geo.Katz.Conn
import OAI.NumberTheory.Transcendence.Geo.Cx.ConeFiber

/-!
# Katz connection on Cell hypercohomology

For `JetData A B` (a coefficient projection + a distinguished absolute
one-form), the jet complex maps quasi-isomorphically to the relative
complex `B` via `p`, assuming regularity. A second projection `q` defines
the connection via the roof. This file transports it through Godement
and Cell cohomology. Scalar Leibniz and naturality are formal from
downstairs roof compatibilities.

The last lemma is a lifting property for a natural square with the
connection on one side and a scalar on the other; it follows from a
purely stalkwise twisted exactness criterion, and allows us to control
residues.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.CDGACoeffs.JetData

variable {J : Type*} [Category* J] {S : Sites J} {T : Sites J}
variable {A : CDGACoeffs S} {B : CDGACoeffs S}

open Classical in
/-- Katz connection; totalized away from the cases of interest. -/
def conn (D : JetData A B) (W : Cell J) (i : ℤ) : AddMonoid.End (B.cx.hcell W i) :=
  if g : D.Good then Cx.conn (g.p.cellCx W) (g.q.cellCx W) i else 0

variable {D : JetData A B} {W : Cell J} {i : ℤ}

lemma conn_eq (g : D.Good) (W : Cell J) (i : ℤ) :
    D.conn W i = Cx.conn (g.p.cellCx W) (g.q.cellCx W) i := dite_eq_left g

lemma conn_p (reg : D.Regular) (x : reg.good.cx.hcell W i) :
    D.conn W i (reg.good.p.hcell W i x) = reg.good.q.hcell W i x := by
  rw [conn_eq reg.good]
  exact Cx.conn_p (reg.qiso.cellCx W) _ x

theorem conn_horizontal (reg : D.Regular) (x : A.cx.hcell W i) :
    D.conn W i (D.π.cxHom.hcell W i x) = 0 := by
  rw [← reg.good.p_unit, Coeffs.Hom.hcell_comp, AddMonoidHom.comp_apply, conn_p reg,
    ← AddMonoidHom.comp_apply, ← Coeffs.Hom.hcell_comp, reg.good.q_unit,
    Coeffs.Hom.hcell_zero, AddMonoidHom.zero_apply]

theorem conn_hpull (reg : D.Regular) {V : Cell J} (f : V ⟶ W)
    (x : B.cx.hcell W i) :
    D.conn V i (B.cx.hpull f i x) = B.cx.hpull f i (D.conn W i x) := by
  obtain ⟨x, rfl⟩ := (reg.qiso.bijective_hcell W i).surjective x
  rw [Coeffs.Hom.hcell_naturality, conn_p reg, conn_p reg,
    Coeffs.Hom.hcell_naturality]

variable {A' : CDGACoeffs T} {B' : CDGACoeffs T} {D' : JetData A' B'}
variable {f : T.Map S} {a : Map f A A'} {b : Map f B B'}

theorem Comm.conn (h : D.Comm D' a b) (reg : D.Regular) (reg' : D'.Regular)
    (x : B.cx.hcell W i) :
    D'.conn W i (b.cx.hcell W i x) = b.cx.hcell W i (D.conn W i x) := by
  obtain ⟨x, rfl⟩ := (reg.qiso.bijective_hcell W i).surjective x
  have eq₁ := Coeffs.Arrow.hcell_square (h.p_map reg.good reg'.good) W i x
  have eq₂ := Coeffs.Arrow.hcell_square (h.q_map reg.good reg'.good) W i x
  simp only [Coeffs.Hom.hcell_arrow] at eq₁ eq₂
  rw [← eq₁, conn_p reg', conn_p reg, eq₂]

variable {R : Type*} [CommRing R] {c : B.ConstMap R} {r r' s u : R}

lemma Deriv.hcell_act (h : D.Deriv c r r') (g : D.Good)
    (x : g.cx.hcell W i) :
    letI := c.scalar
    g.p.hcell W i ((h.act g).hcell W i x) = r • g.p.hcell W i x := by
  let := c.scalar
  rw [← Coeffs.hcell_smulMap]
  exact Coeffs.Hom.hcell_square (h.p_act g) W i x

theorem Deriv.conn_smul (h : D.Deriv c r r') (reg : D.Regular)
    (x : B.cx.hcell W i) :
    letI := c.scalar
    D.conn W i (r • x) = r • D.conn W i x + r' • x := by
  let := c.scalar
  obtain ⟨x, rfl⟩ := (reg.qiso.bijective_hcell W i).surjective x
  rw [← h.hcell_act, conn_p reg, conn_p reg,
    ← AddMonoidHom.comp_apply, ← Coeffs.Hom.hcell_comp, h.q_act, Coeffs.Hom.hcell_add,
    AddMonoidHom.add_apply, Coeffs.Hom.hcell_comp, AddMonoidHom.comp_apply,
    Coeffs.Hom.hcell_comp, AddMonoidHom.comp_apply, Coeffs.hcell_smulMap,
    Coeffs.hcell_smulMap]

lemma hcell_qsub (reg : D.Regular) (c : B.ConstMap R) (s : R)
    (x : reg.good.cx.hcell W i) :
    letI := c.scalar
    (reg.good.qsub c s).hcell W i x =
      D.conn W i (reg.good.p.hcell W i x) - s • reg.good.p.hcell W i x := by
  let := c.scalar
  rw [conn_p reg, Good.qsub, Coeffs.Hom.hcell_sub, AddMonoidHom.sub_apply,
    Coeffs.Hom.hcell_comp, AddMonoidHom.comp_apply, Coeffs.hcell_smulMap]

lemma Deriv.isCart (h : D.Deriv c r r') (g : D.Good)
    (e : r' = s * r - r * u) (ex : h.Exact s) (W : Cell J) :
    letI := c.scalar
    Cx.IsCart ((h.act g).cellCx W) ((g.qsub c u).cellCx W)
      ((g.qsub c s).cellCx W) ((B.cx.smulMap r).cellCx W) := by
  let := c.scalar
  apply Coeffs.isCart_cellCx
  intro j t
  exact ⟨(h.square_stalk g e j t).symm,
    (Cx.cone_map_iff_fiber_map ..).mp (h.qiso_square_stalk g e ex j t)⟩

theorem Deriv.conn_lift (h : D.Deriv c r r') (reg : D.Regular)
    (e : r' = s * r - r * u) (ex : h.Exact s) (y t : B.cx.hcell W i) :
    letI := c.scalar
    D.conn W i y - s • y = r • t →
      ∃ x, r • x = y ∧ D.conn W i x - u • x = t := by
  let := c.scalar
  obtain ⟨y, rfl⟩ := (reg.qiso.bijective_hcell W i).surjective y
  rw [← hcell_qsub reg c, ← Coeffs.hcell_smulMap]
  intro hy
  obtain ⟨x, rfl, rfl⟩ := ((h.isCart reg.good e ex W).mid_exact y t).mp hy
  exact ⟨_, (h.hcell_act reg.good x).symm, (hcell_qsub reg c u x).symm⟩

end OAI.NumberTheory.Transcendence.CDGACoeffs.JetData
