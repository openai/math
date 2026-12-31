module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.EditionWheel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.EdictAct
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.EdictExtract
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowBasis
public import OAI.NumberTheory.Langlands.AG.FlatCycles
import OAI.NumberTheory.Langlands.AG.Cy.CyEmbedding
import OAI.NumberTheory.Langlands.MeadowOpen

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space Shape

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [FlatCyclesAPI R.k]
  [Ground.Basis R.toGround]
  {S : Shape R} {l : ℕ} [NeZero l]

public lemma fullLoft : Function.Surjective (S.loftOp l).eval := by
  have hm := R.meadow_homotopy (S.Wing l)
  have := hm.rep (.id_horiz _)
  have ho := (S.loft_open (l:=l)).2
  have hf := ho.bsmooth.flat
  have := hf.rep (.id_horiz _)
  intro z
  obtain ⟨w,rfl⟩ := Cy.classMap_surjective _ z
  obtain ⟨v,rfl⟩ := Cy.pull_surjective hf ho.pt.injective w
  rw [Cy.classMap_pull]
  obtain ⟨x,e⟩ := hm.bijective.eval.2 (Cy.classMap _ v)
  refine ⟨x,?_⟩
  rw [loftOp,Ground.chartOp,Op.thenAs_eval _ _ _ hf.rep,e]

variable [AngleLaw R] [ChartChow R.k] [LocalDegreeAPI R.k] [ChowPointAPI R.k]
  {X : Space R.k} {f : X ⟶ S.atlas l} {b : Badge S (baseAlg R.k)}
  {x : X (baseAlg R.k)} {c : ECy X (S.overhead l)}

omit [FlatCyclesAPI R.k] [ChartChow R.k] [LocalDegreeAPI R.k] [ChowPointAPI R.k] [Ground.Basis R.toGround] in
public lemma Wheel.iso (w : Wheel f b x) : IsolatedAt w.g (S.loftOrigin l) :=
  IsolatedAt.of_comp (g:= f ≫ wing (f.app x))
    (by rw [w.circle]; exact AngleLaw.isolation.span ..)

variable [Good X]

omit [FlatCyclesAPI R.k] in
lemma Wheel.calculation (w : Wheel f b x)
    (hi : IsolatedAt (f ≫ wing (f.app x)) (spot x))
    (α : Op w.g) (he : α.eval (ECy.eval (𝟙 X) c) = (S.loftOp l).eval (ptClass _)) :
    α.localDegree (S.loftOrigin l) * S.wingMoment f x c = 1 := by
  have hm := R.meadow_strong (S.Wing l)
  have := hm.rep (.id_horiz _)
  have := (AngleLaw.loft S l).rep (.id_horiz _)
  have du := (pt_duality _).strong hm
  obtain ⟨β,hβ⟩ := du.surj (f ≫ wing (f.app x)) (ECy.eval (𝟙 X) c)
  rw [wingMoment,← hβ, localDegree_eval du]
  change _ * β.localDegree (spot x) = 1
  rw [← w.origin,← LocalDegreeAPI.degree_comp α β w.iso (w.origin.symm ▸ hi),
    ← localDegree_eval du]
  rw [Op.thenOp,Op.thenAs_eval _ _ _ (.of_good _),hβ,he,w.circle]
  exact AngleLaw.wing_degree ..

variable [CarrierAPI R.k]

public lemma Wheel.edition_iff (w : Wheel f b x) (hf : Mono f) (hc : ClosedImm (spot x))
    (hi : IsolatedAt (f ≫ wing (f.app x)) (spot x)) :
    edition S f b c ↔ S.wingMoment f x c = 1 := by
  constructor
  · intro h
    obtain ⟨_,g,hg,_,α,he,hα⟩ := h
    have e : g = w.g := (cancel_mono f).mp (hom_ext (fun A v => (hg A v).trans (w.commute A v).symm))
    subst g
    simpa [hα] using w.calculation hi α he
  · intro h _
    have t := AngleLaw.loft S l
    have := t.rep (.id_horiz _)
    have := t.rep (prod.isPullback X _).flip
    have hm := R.meadow_strong (S.Wing l)
    have := hm.rep (.id_horiz _)
    obtain ⟨ξ,hξ⟩ := edict_extract hc (f:= f ≫ wing (f.app x)) ((pt_duality _).strong hm)
      (c := ECy.eval (𝟙 X) c) (show S.wingMoment f x c ≠ 0 by simp [h])
    obtain ⟨α,he⟩ : ∃ α : Op w.g,
        α.eval (ECy.eval (𝟙 X) c) = (S.loftOp l).eval (ptClass _) := by
      rw [w.trace]
      exact edict_act t fullLoft _ w.pb w.zero ξ hξ
    exact ⟨inferInstance,w.g,w.commute,w.iso,α,he,
      by simpa [h] using w.calculation hi α he⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
