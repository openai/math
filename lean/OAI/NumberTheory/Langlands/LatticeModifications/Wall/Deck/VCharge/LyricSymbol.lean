module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.LyricCredit
public import OAI.NumberTheory.Langlands.AG.QC.Line.IsFrame

/-! # Vector on chart to compare with metric and song -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck

open AlgebraicGeometry.Langlands

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
  {Y : Deck O σ} {D : Setting R} {r : Reading D O}
  {F : FieldOver R.toGround} {C : Scene S F} {ct : Y.Activation r C} {P : Y.Spar}
  {K : CFF.FunctionField R.k} {T : Finset K.Places} {b : BG Y.special K T}
  {j : Y.Chart b} {U : Finset K.Places} {δ : ℝ}

namespace VCharge

abbrev totalLine (m : VCharge P) := m.total.line.val
abbrev totalSheaf (m : VCharge P) := m.totalLine.sheaf
abbrev line (m : VCharge P) := m.special.val
abbrev sheaf (m : VCharge P) := m.line.sheaf

theorem iso_frame (m : VCharge P) {A} (x : Y.special.space A) {v}
    (hv : m.totalLine.IsFrame v) : m.line.IsFrame (m.iso.hom.app x v) := by
  rw [QC.Line.isFrame_iff_smul]
  intro n
  obtain ⟨a,e⟩ := QC.Line.isFrame_iff_smul.mp hv (m.iso.inv.app x n)
  exact ⟨a,(m.iso.hom.app_smul x a v).symm.trans
    ((congrArg (m.iso.hom.app x) e).trans (QC.hom_inv_app ..))⟩

structure Symbol (m : VCharge P) (j : Y.Chart b) where
  v : m.totalSheaf.obj j.render
  d : m.totalSheaf.obj j.render →ₗ[j.algebra] j.algebra

namespace Symbol

variable {m : VCharge P} (q : Symbol m j)

def p := q.d q.v

def main : m.sheaf.obj b.main.pt :=
  m.iso.hom.app _ (m.totalSheaf.map _ j.lift q.v)

def vec : m.sheaf.obj b.song.gen :=
  m.sheaf.map (K.regGen _) rfl q.main

def weights (w : K.Places) : ℝ :=
  b.song.order m.special w q.vec

def Good (U : Finset K.Places) : Prop :=
  ∃ h : (T : Set K.Places) ⊆ U, IsUnit (K.regReg h (j.bg q.p))

theorem exists_good (m : VCharge P) (j : Y.Chart b) (w : K.Places) (hw : w ∉ T) :
    ∃ (q : Symbol m j) (V : Finset K.Places), T ⊆ V ∧ w ∉ V ∧ ∀ U, V ⊆ U → q.Good U := by
  classical
  let f := j.bg ≫ K.regLoc hw ≫ K.locRes w
  obtain ⟨v,d,h⟩ := m.totalLine.exists_pair_notMem j.render (RingHom.ker f.hom)
    (RingHom.ker_ne_top _)
  obtain ⟨ne,zero⟩ := (K.residue_ne w (K.regLoc hw (j.bg (d v)))).mp h
  let r : K.Generic := K.regGen T (j.bg (d v))
  have hz : K.ord w r = 0 := zero
  have fin : {i | r⁻¹ ∉ K.localRing i}.Finite := K.regular_cofinite _
  refine ⟨⟨v,d⟩, T ∪ fin.toFinset, Finset.subset_union_left, ?_, fun U hU => ?_⟩
  · simp [hw,K.mem_localRing,K.ord_inv,hz]
  · have hu : r⁻¹ ∈ K.reg U := K.mem_reg.mpr fun i hi => by
      by_contra h'
      exact hi (hU (Finset.mem_union_right _ (fin.mem_toFinset.mpr h')))
    exact ⟨Finset.subset_union_left.trans hU, isUnit_iff_exists_inv.mpr
      ⟨⟨_,hu⟩,Subtype.ext (mul_inv_cancel₀ (show r ≠ 0 from fun h => ne (Subtype.ext h)))⟩⟩

theorem map_main {A} (f : K.Reg T ⟶ A) {x}
    (h : Y.special.space.map f b.main.pt = x) :
    m.sheaf.map f h q.main =
      m.iso.hom.app _ (m.totalSheaf.map (j.bg ≫ f)
        (by rw [Space.map_comp,j.lift,← Y.spIncl.naturality,h]) q.v) := by
  exact (m.iso.hom.naturality f h _).symm.trans
    (congrArg (m.iso.hom.app x) (m.totalSheaf.map_map _ _ j.lift
      ((Y.spIncl.naturality ..).symm.trans (congrArg _ h)) _))

theorem frame_main {A} (f : K.Reg T ⟶ A) {x}
    (h : Y.special.space.map f b.main.pt = x) (hu : IsUnit (f (j.bg q.p))) :
    m.line.IsFrame (m.sheaf.map f h q.main) := by
  rw [q.map_main]
  exact m.iso_frame _ (m.totalLine.isFrame_map_of_pair _ q.d _ _ hu)

theorem vec_ne (hq : q.Good U) : q.vec ≠ 0 := by
  obtain ⟨_,hu⟩ := hq
  obtain ⟨e,h⟩ := q.frame_main (K.regGen _) rfl (hu.map (K.regGen U).hom)
  refine h.symm.trans_ne ?_
  intro h
  exact zero_ne_one (e.coeff_zero.symm.trans ((congrArg e.coeff h.symm).trans e.coeff_vec))

theorem sum (hq : q.Good U) : ∑ w ∈ U, q.weights w = b.degree (EPicR.cls m.special) := by
  refine (b.song.degreeR_cls_sum _ (q.vec_ne hq) _ fun w hw => ?_).symm
  obtain ⟨h,hu⟩ := hq
  have nt : w ∉ (T : Set K.Places) := fun h' => hw (h h')
  obtain ⟨e,he⟩ := q.frame_main (K.regLoc nt) (congrArg RootPt.pt (b.off _ nt))
    (hu.map (K.regLoc (show w ∉ (U : Set K.Places) from hw)).hom)
  have hy : Y.special.space.map (K.locGen w) (b.song.loc w) = b.song.gen := by
    rw [← (b.song.edge w).2, show b.song.arrow w = _ from b.arrow_off w nt, GD.tgt_id]
    rfl
  have ev : (e.map (K.locGen w) hy).vec = q.vec := by
    erw [QC.Line.Frame.vec_map,he,m.sheaf.map_map]; rfl
  rw [b.song.order_off m.special w (b.arrow_off w nt) e hy,← ev]
  exact (congrArg (K.ord w) (e.map _ hy).coeff_vec).trans (K.ord_one w)

end Symbol

end VCharge

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
