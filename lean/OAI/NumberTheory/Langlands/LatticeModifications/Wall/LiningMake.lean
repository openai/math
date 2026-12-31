module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LiningAPI.Lining
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Drain
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar
import OAI.NumberTheory.Langlands.AG.LiningGeometry

/-! # Lift to a valid layer -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S}

private lemma diag (v : O.Valid) : OpenImm (diagonal O.forget) := by
  obtain ⟨X,f,cp,s⟩ := v.charted.atlas
  have := v.charted.fpqcSheaf
  exact chart_diag_open cp.etale (v.etale cp) s

private lemma gen {K : R.Alg} (af : IsAffine R.line) (hK : IsField K)
    (x : R.Coord K) (h : x ≠ 0) (p : PrimeSpectrum K) :
    point (X := R.line) x p ∈ R.generic := by
  rintro ⟨⟨C,y,q⟩,e⟩
  let := hK.toField
  obtain ⟨D,_,_,a,b,-,-,he⟩ := (point_eq_iff_field ..).mp e.symm
  have ee : R.line.map a x = R.line.map a (0 : R.Coord K) := by
    rw [he]
    exact (map_zero (core.map R.p b).hom).trans (map_zero (core.map R.p a).hom).symm
  obtain ⟨A,⟨i⟩⟩ := af
  apply h
  refine ((Space.isIso_iff_bijective i.inv).mp inferInstance _).1 ?_
  have u := congrArg i.inv.app ee
  erw [i.inv.naturality,i.inv.naturality] at u
  change @Eq (A ⟶ K) _ _
  ext t
  exact a.hom.injective (congrArg (fun f : A ⟶ _ => f.hom t) u)

private lemma unique (v : O.Valid) {A} {x y : O.space A} (af : IsAffine R.line)
    (h : O.forget.app x = O.forget.app y)
    (sp : ∀ {K} (f : A ⟶ K), IsField K →
      R.line.map f (O.t.app x) = (0 : R.Coord K) →
      O.space.map f x = O.space.map f y) :
    x = y := by
  apply open_diag_ext (diag v) h
  intro K a hk
  by_cases z : R.line.map a (O.t.app x) = (0 : R.Coord K)
  · exact sp a hk z
  · apply v.iso.unique_app <;> rw [O.forget.naturality]
    · exact fun p => gen af hk _ z p
    · rw [O.forget.naturality,h]

private lemma localize (v : O.Valid) {A B : R.Alg} [IsLocalRing B] {x y : O.space A}
    (h : O.forget.app x = O.forget.app y) (f : A ⟶ B) (hf : IsLocalHom f.hom)
    (e : O.space.map f x = O.space.map f y) : x = y := by
  let q : PrimeSpectrum B := ⟨IsLocalRing.maximalIdeal B, inferInstance⟩
  let z : pb O.forget O.forget A := ⟨(x,y),h⟩
  have hit : point z (primeMap f q) ∈ Set.range (ptMap (diagonal O.forget)) := by
    rw [← point_map]
    exact ⟨point _ q, congrArg (point · q) (Subtype.ext (Prod.ext rfl e))⟩
  obtain ⟨s,hs,w⟩ := (diag v).near hit
  obtain ⟨_,he⟩ := w (𝟙 A)
    (hf.map_nonunit s (IsLocalRing.notMem_maximalIdeal.mp hs))
  rw [map_id] at he
  exact (congrArg (·.val.1) he.symm).trans (congrArg (·.val.2) he)

private lemma lining_make (af : IsAffine R.line)
    (aa : ∀ (S : Shape R) (l : ℕ), IsAffine (S.atlas l)) : LiningAPI R where
  ext v := unique v af
  ext_local v := localize v
  lift {S O} v {U V} b i g sq hi all := by
    have := af.qcSepScheme
    have := v.charted.fpqcSheaf
    have := (aa S O.level).scheme
    have co : ClosedImm R.origin := .of_comp
      (show ClosedImm (𝟙 _) from .of_isIso _) (QcSepScheme.sep R.line)
    let t := b ≫ prod.fst ..
    let Z := pb t R.origin
    let a : Z ⟶ U := pb.fst ..
    have ca := co.pb_fst t
    have pts {A} (z : Z A) : ∃ y, i.app y = a.app z := all _ z.2
    choose w hw using @pts
    let j : Z ⟶ V := {
      app := w
      naturality f x := hi (by rw [hw,a.naturality,i.naturality,hw]) }
    have fac : j ≫ i = a := hom_ext @hw
    have sq0 : (j ≫ g) ≫ O.forget = a ≫ b := by rw [Category.assoc,sq,←Category.assoc,fac]
    obtain ⟨_,e,c,r⟩ := v.charted.atlas
    have field {K : CommAlgCat R.k} (h : IsField K) (u : U K) :
        (∃ z, a.app z = u) ∨ (∃! x, O.forget.app x = b.app u) := by
      by_cases hz : t.app u = (0 : R.Coord K)
      · exact .inl ⟨⟨(u,default),hz⟩,rfl⟩
      · exact .inr (v.iso _ (fun p => gen af h _ hz p))
    obtain ⟨F,f0,fz⟩ := chart_lift b a (j ≫ g) ca (diag v) (v.etale c) r sq0 field
    refine ⟨F, f0, ?_⟩
    have eq {A} (x : V A) : O.forget.app ((i ≫ F).app x) = b.app (i.app x) :=
      congrArg (fun f => f.app (i.app x)) f0
    ext A x : 1
    refine unique v af ((eq x).trans (congrArg (fun f => f.app x) sq.symm)) ?_
    intro K h _ hz
    rw [← Hom.naturality, ← g.naturality]
    have hh : t.app (i.app (V.map h x)) = (0 : R.Coord K) :=
      (congrArg Prod.fst (eq _).symm).trans
        (((i ≫ F) ≫ O.t).naturality .. |>.trans hz)
    let z : Z K := ⟨(i.app (V.map h x),default),hh⟩
    have hz : j.app z = V.map h x := hi (hw z)
    exact (congrArg (fun f => f.app z) fz).trans (congrArg g.app hz)

public lemma lining (R : Roster) : LiningAPI R :=
  lining_make R.isAffine_line fun S l => S.atlas_affine l

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
