module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Tint

/-!
# Presenting a polarized cover
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio

open CategoryTheory Sites Shape

variable {k : Type} [Field k] {D : Display k}
variable {G : Type} [Group G] [TopologicalSpace G]
variable {S T : Type} {L : TransLaw D G} {σ : Sheeting G S}
variable {P : Sheet D T} {A : Tint P}

abbrev sky (L : TransLaw D G) {ν} (h : Polar σ ν) : Tint (L.push σ) where
  double := L.push ν
  over _ _ := h.proj _
  swap _ _ := h.swap _

private theorem at_sheet [IsSite D] [Finite T] (h : Universal L) (Y : D.Test)
    (y : Y.base.space) (e : S ≃ T) (P : Sheet D T) :
    ∃ σ, ∃ u : Knot (L.push σ) P, u.val Y y = e := by
  obtain ⟨τ,⟨b⟩⟩ := h.sheet_essSurj P
  let r := e.trans (b.val Y y).toPerm.symm
  let σ : Sheeting G S := {
    toFun g := .ofPerm ((r.trans (τ g).toPerm).trans r.symm)
    map_one' := Shuffle.ext (by simp)
    map_mul' _ _ := Shuffle.ext (by simp)
    continuous_toFun :=
      (continuous_of_discreteTopology
        (f := fun p : Shuffle T => Shuffle.ofPerm
          ((r.trans p.toPerm).trans r.symm))).comp τ.continuous }
  have hr : SheetEquivariance σ τ r := by
    intro g s
    exact r.apply_symm_apply _
  let q : Knot (L.push σ) (L.push τ) := ⟨hr.sheet L,fun _ _ => r.bijective⟩
  let a : Knot (L.push τ) P := ⟨.change b,fun X x => (b.val X x).toPerm.bijective⟩
  exact ⟨_,q.trans a,funext fun _ => (b.val Y y).toPerm.apply_symm_apply _⟩



theorem sheet_literal {τ : Sheeting G T} (h : Universal L)
    (f : SheetMap (L.push σ) (L.push τ)) (Y y) :
    SheetEquivariance σ τ (f.val Y y) ∧ ∀ X x, f.val X x = f.val Y y := by
  obtain ⟨a,⟨ha,rfl⟩,-⟩ := h.sheet_read f
  exact ⟨ha,fun _ _ => rfl⟩

/-- Any polarized double over the given sheet has a polar presentation. -/
theorem rainbow [Finite T] [IsSite D] (h : Universal L)
    (u : Knot (L.push σ) P) (A : Tint P) :
    ∃ ν, ∃ g : Polar σ ν, Nonempty (Tint.KnotOver u (sky L g) A) := by
  obtain ⟨Y,⟨y⟩⟩ := h.hasTest
  let e := (Equiv.ofBijective _ (u.bij Y y)).prodCongr (Equiv.refl Poles)
  obtain ⟨ν,q,r⟩ := at_sheet h Y y e A.double
  let b := u.symm.toSheetMap.comp (A.fst.comp q.toSheetMap)
  let c := q.symm.toSheetMap.comp (A.reverse.comp q.toSheetMap)
  have f := sheet_literal h b Y y
  have s := sheet_literal h c Y y
  have br : b.val Y y = Prod.fst := by
    funext p
    change u.symm.val Y y (q.val Y y p).1 = _
    rw [r]; exact u.symm_val_val ..
  have cr : c.val Y y = flip := by
    funext p
    change q.symm.val Y y (flip (q.val Y y p)) = _
    apply (q.bij Y y).1; rw [q.val_symm_val,r]; rfl
  rw [br] at f
  rw [cr] at s
  refine ⟨ν, ⟨f.1,s.1⟩, ⟨⟨q,fun X x p => ?_,fun X x p => ?_⟩⟩⟩
  · exact (u.symm.bij X x).1 ((congrFun (f.2 X x) p).trans (u.symm_val_val ..).symm)
  · exact (q.symm.bij X x).1 ((congrFun (s.2 X x) p).trans (q.symm_val_val ..).symm)
theorem same_stars (h : Universal L)
    {u : Knot (L.push σ) P} {ν ν'} {g : Polar σ ν} {g' : Polar σ ν'}
    (q : Tint.KnotOver u (sky L g) A) (q' : Tint.KnotOver u (sky L g') A) :
    ∃ w, SheetEquivariance ν ν' w ∧ (∀ p, (w p).1 = p.1) ∧
      ∀ p, flip (w p) = w (flip p) := by
  obtain ⟨X,⟨x⟩⟩ := h.hasTest
  let v := q.trans q'.symm
  exact ⟨_,(sheet_literal h v.toSheetMap X x).1,
    fun p => (v.over X x p).trans (u.symm_val_val ..), v.swap X x⟩

theorem same_color {ν ν'} (g : Polar σ ν) (g' : Polar σ ν')
    {w} (hw : SheetEquivariance ν ν' w)
    (b : ∀ p, (w p).1 = p.1) (c : ∀ p, flip (w p) = w (flip p))
    {x s} (hx : σ x s = s) : polarity ν x s = polarity ν' x s := by
  let p := (s,Poles.pos)
  have m : (w p).2.val ≠ 0 := fun e => by
    have h := (w p).2.property
    rw [e] at h
    norm_num at h
  have a := Tint.odd c (ν x p).1 (ν x p).2
  rw [Prod.mk.eta,g.proj,hx,hw] at a
  have d := g'.shift x (w p).1 (w p).2
  rw [Prod.mk.eta,b,mul_comm] at d
  exact mul_right_cancel₀ m (a.symm.trans d)
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio
