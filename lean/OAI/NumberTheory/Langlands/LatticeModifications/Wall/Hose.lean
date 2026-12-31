module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.VClosed.VClosed
import OAI.NumberTheory.Langlands.TwoStageGlue
import OAI.NumberTheory.Langlands.AG.UnramDiag

/-! # Reading layers over v-closed rings -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory IsLocalRing

public lemma hose_chart {k : Type} [Field k] [ChartedAPI k] {X : Space k}
    (hx : Charted X) {A : CommAlgCat.{0} k} (hv : VClosed A) (x : X A) :
    ∃ (B : CommAlgCat.{0} k) (f : Spec B ⟶ X) (_ : PQPChart f) (b : B ⟶ A),
      f.app b = x := by
  have := hv.isLocal
  obtain ⟨Y,g,hg,hs⟩ := hx.atlas
  obtain ⟨p,hp⟩ := hs (point x (closedPoint A))
  have := hg.domain.qcSepScheme
  obtain ⟨c,hc⟩ := Chart.cover p
  rw [← c.range_ptMap] at hc
  obtain ⟨q,rfl⟩ := hc
  let hf : PQPChart (c.ι ≫ g) :=
    ⟨hg.domain.openImm c.openImm, ChartedAPI.etale_comp c.openImm.etale hg.etale⟩
  obtain ⟨b,hb,-⟩ := hf.etale.lift_vClosed hv x q (by simpa using hp)
  exact ⟨_,_,hf,b,hb⟩

variable {R : Roster} [ChartedAPI R.k] {S : Shape R} {O : Layer S}
  {A : R.Alg} {K : Type} [Field K] [Algebra R.k K]

public lemma Layer.Valid.hose (ho : O.Valid) (hv : VClosed A) (ρ : A ⟶ CommAlgCat.of R.k K)
    (loc : IsLocalHom ρ.hom) {x y : O.space A} (e : O.forget.app x = O.forget.app y)
    (he : O.space.map ρ x = O.space.map ρ y) : x = y := by
  obtain ⟨B,f,hf,b,rfl⟩ := hose_chart ho.charted hv x
  obtain ⟨c,rfl,hc⟩ := hf.etale.lift_chart hv ρ loc y (b ≫ ρ)
    ((f.naturality _ _).trans he)
  let j := f ≫ O.forget
  let z : pb j j A := ⟨(b,c),e⟩
  have := hv.isLocal
  have hp : primeMap ρ ⊥ = closedPoint A := by
    ext a
    change ρ.hom a = 0 ↔ ¬ IsUnit a
    rw [← isUnit_map_iff ρ.hom, isUnit_iff_ne_zero, not_not]
  have hit : point z (closedPoint A) ∈ Set.range (ptMap (diagonal j)) := by
    rw [← hp, ← point_map]
    exact ⟨point ((Spec B).map ρ c) ⊥,
      congrArg (point · ⊥) (Subtype.ext (Prod.ext hc rfl))⟩
  obtain ⟨t,ht⟩ := (ho.etale hf).etale_diag.exists_lift_localRing z hit
  exact congrArg f.app ((congrArg (·.val.1) ht.symm).trans (congrArg (·.val.2) ht))

public lemma Layer.Valid.hose_fill [IsAlgClosed K] (ho : O.Valid) (hv : VClosed A)
    (ρ : A ⟶ CommAlgCat.of R.k K) (loc : IsLocalHom ρ.hom)
    (x : (R.line ×ₛ S.atlas O.level) A) (y : O.space (.of R.k K))
    (e : (R.line ×ₛ S.atlas O.level).map ρ x = O.forget.app y) :
    ∃ a, O.forget.app a = x ∧ O.space.map ρ a = y := by
  obtain ⟨B,f,hf,b,rfl⟩ := hose_chart ho.charted (VClosed.field K) y
  obtain ⟨c,he,hc⟩ := (ho.etale hf).lift_chart hv ρ loc x b e.symm
  exact ⟨f.app c,he,(f.naturality ρ c).symm.trans (congrArg f.app hc)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
