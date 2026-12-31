module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Watch
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.VClosed.VClosed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Lifeguard
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hose

/-! # Upstream lifting along refinements -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory Space

variable {R : Roster} {S : Shape R} {O P : Layer S} {D : Setting R}
  {r : Reading D O} {s : Reading D P} {f : O.Map P}

lemma generic {K : Type} [Field K] [Algebra R.k K]
    [PerfectRing (CommAlgCat.of R.k K) R.p]
    {x : (R.line ×ₛ S.atlas O.level) (CommAlgCat.of R.k K)}
    (hx : x.1 ≠ (0 : R.Coord _)) (q) :
    ptMap prod.fst (point x q) ∈ R.generic := by
  rw [show q = ⊥ from Subsingleton.elim ..,Ground.generic_eq,ptMap_point]
  intro he
  exact hx ((ConcreteCategory.bijective_of_isIso (core.proj R.p _)).injective
    (((R.coordinate.zeroSet_field (K:=K) x.1).mp he).trans
      (map_zero (core.proj R.p (CommAlgCat.of R.k K)).hom).symm))


set_option backward.isDefEq.respectTransparency.types false in
lemma field_fill {K : Type} [Field K] [Algebra R.k K] [IsAlgClosed K]
    [PerfectRing (CommAlgCat.of R.k K) R.p]
    (w : S.Watch) (ho : O.Valid) (hp : P.Valid) (hf : f.Reads r s)
    (x : (R.line ×ₛ S.atlas O.level) (CommAlgCat.of R.k K))
    (y : P.space (CommAlgCat.of R.k K))
    (ht : P.t.app y = (R.ram f.e).app x.1)
    (hb : P.base.app y = (S.forget f.le).app x.2) :
    ∃ z, O.forget.app z = x ∧ f.map.app z = y := by
  by_cases h : x.1 = (0 : R.Coord _)
  · obtain ⟨i,e⟩ := w.climb x.2
    let b : P.sp _ := ⟨y,ht.trans ((R.ram_zero_iff ..).mpr h)⟩
    obtain ⟨d,hd⟩ := s.surj i b (hb.trans (by rw [← e];exact S.forget_forget ..))
    let a := r.pick i d
    exact ⟨a.val, Prod.ext (a.2.trans h.symm) ((r.base ..).trans e),
      congrArg Subtype.val ((hf i d).trans hd)⟩
  · obtain ⟨z,rfl,_⟩ := ho.iso x (generic (O:=O) h)
    have hy : P.t.app y ≠ (0 : R.Coord _) := by rwa [ht,Ne,R.ram_zero_iff]
    refine ⟨z,rfl,(hp.iso.unique_app (generic (O:=P) (x:=P.forget.app y) hy) ?_).symm⟩
    exact Prod.ext (ht.trans (f.t z).symm) (hb.trans (f.base z).symm)


open Polynomial
lemma perfect_v {A : R.Alg} (hv : VClosed A) : PerfectRing A R.p := by
  have := hv.domain
  have : CharP A R.p := charP_of_injective_algebraMap (algebraMap R.k A).injective R.p
  exact hv.perfect R.p

lemma root_v {A : R.Alg} (hv : VClosed A) (e : ℕ+) (t : R.Coord A) :
    ∃ u, (R.ram e).app u = t := by
  have := hv.domain
  have := perfect_v hv
  have g := ConcreteCategory.bijective_of_isIso (core.proj R.p A)
  let c := (core.proj R.p A).hom
  obtain ⟨v,hv⟩ := hv.root _ (monic_X_pow_sub_C (c t) e.pos.ne')
    (by rw [degree_X_pow_sub_C e.pos]; positivity)
  obtain ⟨u,rfl⟩ := g.2 v
  refine ⟨u,g.1 ?_⟩
  change c (u ^ (e:ℕ)) = c t
  rw [map_pow]
  simp only [eval_sub,eval_pow,eval_X,eval_C] at hv
  exact sub_eq_zero.mp hv

open IsLocalRing


public lemma Layer.Map.Reads.upstream [ChartedAPI R.k] (hf : f.Reads r s)
    (w : S.Watch) (ho : O.Valid) (hp : P.Valid) {A : R.Alg} (hv : VClosed A)
    (x : (R.line ×ₛ S.atlas O.level) A) (y : P.space A)
    (ht : P.t.app y = (R.ram f.e).app x.1)
    (hb : P.base.app y = (S.forget f.le).app x.2) :
    ∃ z, O.forget.app z = x ∧ f.map.app z = y := by
  have := hv.isLocal
  let K := ResidueField A
  let j : A ⟶ CommAlgCat.of R.k K := CommAlgCat.ofHom (IsScalarTower.toAlgHom R.k A K)
  have hloc : IsLocalHom j.hom := ⟨fun a => (isUnit_map_iff (residue A) a).mp⟩
  have : IsAlgClosed K := hv.field_quotient _ residue_surjective
  have : PerfectRing (CommAlgCat.of R.k K) R.p :=
    perfect_v (VClosed.field K)
  obtain ⟨z,hz,ez⟩ := field_fill w ho hp hf ((R.line ×ₛ S.atlas O.level).map j x)
    (P.space.map j y) (by rw [P.t.naturality,ht]; exact (Space.Hom.naturality ..).symm)
    (by rw [P.base.naturality,hb]; exact (Space.Hom.naturality ..).symm)
  obtain ⟨u,rfl,rfl⟩ := ho.hose_fill hv j hloc x z hz.symm
  refine ⟨u,rfl,hp.hose hv j hloc (Prod.ext ((f.t u).trans ht.symm)
    ((f.base u).trans hb.symm)) ?_⟩
  exact (f.map.naturality j u).symm.trans ez

public lemma Layer.Map.Reads.climbs [ChartedAPI R.k] (hf : f.Reads r s)
    (w : S.Watch) (ho : O.Valid) (hp : P.Valid) {A : R.Alg} (hv : VClosed A) :
    Function.Surjective (f.map.app (A:=A)) := by
  intro y
  obtain ⟨t,ht⟩ := root_v hv f.e (P.t.app y)
  obtain ⟨b,hb⟩ := S.climb f.le (P.base.app y)
  obtain ⟨z,_,hz⟩ := hf.upstream w ho hp hv (t,b) y ht.symm hb.symm
  exact ⟨z,hz⟩

public lemma ascend [ChartedAPI R.k] (w : S.Watch) : AscendAPI S where
  lift hf ho hp A _ := hf.climbs w ho hp (VClosed.of_frac A.K)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
