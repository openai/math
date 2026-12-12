module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.PointProof
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.LineAPI
public import OAI.NumberTheory.Transcendence.Eff.Polynomial
public import OAI.NumberTheory.Transcendence.Eff.Localization
public import OAI.NumberTheory.Transcendence.Eff.Matrix

/-! # Effective lines and units

-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.LineProof

open AGFrame Symbolic

open Curves Polynomial

/-! ## Punctured line -/

lemma lines : GoalOf @LineAPI.lines := by
  eff_intro' k
  eff_split
  · eff_enum fun p : {p : k[X] // p ≠ 0} => ⟨p.1,p.2⟩
    · exact fun L => ⟨⟨_,L.ne⟩,rfl⟩
    · eff
    · eff
  · eff_intro l m
    eff_via (l.d = m.d)
    · eff
    · cases l; cases m; simp

lemma punctured : GoalOf @LineAPI.punctured := by
  unfold Line.punctured; eff

lemma map : GoalOf @LineAPI.map := by
  unfold Line.map; eff

@[local effect] lemma line : GoalOf @LineAPI.line := by
  eff_intro' k L
  let T := Localization.Away L.d
  eff_change enumRing T ∧ₑ decEqE T ∧ₑ getE (algebraMap k T) ∧ₑ
    getE (algebraMap k[X] T) ∧ₑ getE (algebraMap k[X] T X)
  eff

lemma eval : GoalOf @LineAPI.eval := by
  eff_intro' k M L ι z h
  eff_change getE (IsLocalization.Away.lift (S := Localization.Away L.d)
    (g := eval₂RingHom ι z) L.d h)
  eff_apply LocalizationEff.away_lift k[X] M (eval₂RingHom ι z) L.d h <;> eff

lemma fraction : GoalOf @LineAPI.fraction := by
  eff_intro' k L x
  eff_search
  · obtain ⟨n,p,h⟩ := IsLocalization.Away.surj L.d x
    exact ⟨(p,n),h⟩
  · eff
  · eff

/-! ## Units -/

lemma unitMap [RegAPI] : GoalOf @LineAPI.unitMap := by
  unfold Scheme.Hom.unitMap; eff

@[local effect] lemma evalΓ : GoalOf @LineAPI.evalΓ := by
  eff_intro' R S X x
  eff_have : getE x.evalΓ
  · eff_intro s
    eff_aux eff_apply recoverScalar
    simp only [← Scheme.pt.evalΓ_map]; eff
  unfold Scheme.pt.evalUnit
  eff

lemma ofValue :
    Can (ER R, ALL u : Rˣ, getE (u : R) ⟶ₑ getE u) := by
  eff_intro' R u
  eff_search_eq fun v => v.val = u.val
  · exact fun _ => Units.ext_iff.symm
  · eff
  · eff

/-! ## Affine line and multiplicative group -/

variable [ViewAPI]

@[local effect] lemma a1 : GoalOf @LineAPI.a1 := by
  eff_intro' R
  let v := RingView.poly R
  let S := R[X]
  eff_change schemeData v.spec ∧ₑ getE (v.global X) ∧ₑ getE v.global ∧ₑ
    fullMapData (base (Sp S)) v.spec (𝟙 (Sp S)) ∧ₑ fullMapData v.spec (base (Sp S)) (𝟙 (Sp S))
  eff_aux eff_have := ViewAPI.spec R S Polynomial.C v
  eff_aux eff_have := ViewAPI.global R S Polynomial.C v
  eff

lemma point : GoalOf @LineAPI.point := by
  eff_intro' R A φ
  eff_change pointData (RingView.poly R).spec (Sp.pt φ); eff

variable [RegAPI] [FullMapAPI]

@[local effect] lemma gm : GoalOf @LineAPI.gm := by
  eff_intro' R
  eff_have h : schemeData (Gm R) ∧ₑ getE (Gm.toA1 R)
  · eff_change monoData (Gm.toA1 R)
    eff_aux eff_apply introMonoData
    eff_intro' A ρ G y _
    eff_kvia y.support ∈ (A1 R).X.basicOpen (A1.coord R)
    · eff
    · rw [← Gm.opensRange_toA1, Scheme.pt.mem_range_pt_iff]; rfl
  eff_split
  · eff
  eff_split
  · eff_aux eff_apply ofValue
    rw [← Gm.toA1_coord]
    eff
  · eff

@[local effect] lemma lift : GoalOf @LineAPI.lift := by
  eff_intro' R S X f
  eff_split
  · eff_intro s
    eff_aux eff_apply introFull
    eff_intro' A σ G x _
    eff_split
    · eff_apply introNames
      simp only [names_affineLine,Scheme.pt.evalΓ_pt,A1.lift_coord]
      eff
    · rw [← Scheme.pt.pt_comp,A1.lift_π]
      eff_apply ofPtBase; eff
  · eff_intro u
    eff_aux eff_apply introFull
    eff_intro' A σ G x _
    eff_split
    · eff_apply introNames
      simp only [names_gm,Scheme.pt.evalΓ_pt,Gm.lift_coord_val]
      eff
    · rw [← Scheme.pt.pt_comp,Gm.lift_π]
      eff_apply ofPtBase; eff

@[local effect] lemma ofCoord : GoalOf @LineAPI.ofCoord := by
  eff_intro' R X
  unfold A1.ofCoord Gm.ofCoord; eff

lemma cart : GoalOf @LineAPI.cart := by
  eff_intro' R S u
  eff_have pr : ESCH R X, fullMapData X (base (Sp S)) (X.π ≫ u)
  · eff_intro' X
    eff_apply FullMapAPI.comp (Y := base (Sp R)) <;> eff
  unfold A1.cart Gm.cart; eff

lemma sectionOf : GoalOf @LineAPI.sectionOf := by
  eff_intro' R
  eff_split
  · eff_intro r
    eff_change getE (A1.ofCoord (globalBase R r))
    eff
  · eff_intro u
    let s : (Γ((base (Sp R)).X, ⊤))ˣ := Sp.globalUnit u
    eff_have : getE s
    · eff_aux eff_apply ofValue
      eff_change getE (globalBase R u.val)
      eff
    eff_change getE (Gm.ofCoord s)
    eff

lemma pt [PointAPI] : GoalOf @LineAPI.pt := by
  eff_intro' R A s
  eff_have : getE (⇑(A1.ptEquiv s))
  · eff_intro x
    rw [A1.ptEquiv_apply]
    eff
  eff_have : getE (⇑(Gm.ptEquiv s))
  · eff_intro x
    rw [Gm.ptEquiv_apply]
    eff
  eff_split
  · eff
  eff_split
  · eff_intro t
    eff_search_eq fun x => A1.ptEquiv s x = t
    · exact fun _ => (A1.ptEquiv s).eq_symm_apply.symm
    · eff
    · eff
  eff_split
  · eff
  eff_intro u
  eff_search_eq fun x => Gm.ptEquiv s x = u
  · exact fun _ => (Gm.ptEquiv s).eq_symm_apply.symm
  · eff
  · eff

theorem assemblyStep [PointAPI] : LineAPI where
  lines := lines
  punctured := punctured
  map := map
  line := line
  eval := eval
  fraction := fraction
  evalΓ := evalΓ
  unitMap := unitMap
  a1 := a1
  point := point
  gm := gm
  lift := lift
  ofCoord := ofCoord
  cart := cart
  sectionOf := sectionOf
  pt := pt

end OAI.NumberTheory.Transcendence.Effective.LineProof
