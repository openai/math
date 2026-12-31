module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.CanalCurrent
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico.PorticoFee

/-!
# Fees of reading porticos trace the current.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape
variable {R : Roster} {S S' : Shape R} {T : Trait S} {T' : Trait S'}
  {O : Layer S} {O' : Layer S'} {M : Model O T} {N : Model O' T'}
  {U : Space R.k} {src : U ⟶ M.space} {D : Setting R}

variable {c : Current S S'} {P : Portico M N src} {p : Scan D O.reed} {q : Scan D O'.reed}
  {b : Bar R} {r : Ray S b} {d : D.Stone}

private lemma special {x} (h : Here M p r d x) :
    ∃ z, M.spIncl.app z = M.space.map b.red x ∧ M.special.map.app z = p.pick r.i d :=
  ⟨⟨(_,p.pick r.i d),(M.map.naturality ..).trans h.pick⟩,rfl,rfl⟩

lemma Here.not_unit {x} (h : Here M p r d x) : ¬ IsUnit (M.param.val x) := by
  obtain ⟨z,e,_⟩ := special h
  intro H
  have l := H.map b.red.hom
  change IsUnit (b.red (M.param.val x)) at l
  rw [M.param.map, ← e] at l
  change IsUnit (core.proj _ _ (M.flexBase.app _)) at l
  rw [M.foyer_zero] at l
  rw [map_zero] at l
  exact not_isUnit_zero l

lemma faces_iff {A x} {i : Inspector S A} :
    faces M x i ↔ projects M (M.spIncl.app x) i.x := by
  unfold faces projects
  rw [show M.map.app (M.spIncl.app x) = (M.special.map.app x).1 from x.2]
  rfl

lemma Reads.special (e : Reads c P p q)
    ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (u : M.port src (CommAlgCat.of R.k K)) (i d)
    (h : M.special.map.app ((M.gate src).app u) = p.pick i d) :
    ∃ j, c.star i j ∧ P.top.app u = q.pick j d := by
  obtain ⟨j,s,t⟩ := e.runs.special u i
    ((congrArg O.spBase.app h).trans (p.base i d))
  exact ⟨_,s,e.picks u i j d s h t⟩

lemma Reads.ray (e : Reads c P p q)
    (u : U b.v.R) (h : Here M p r d (src.app u)) :
    ∃ s, c.link r s ∧ Here N q s d (P.tgt.app u) := by
  obtain ⟨s,f,g⟩ := e.runs.ray u r h.time h.data
  refine ⟨s,f,(P.base u).trans h.time,g,?_⟩
  obtain ⟨z,hz,j⟩ := Canal.special h
  let w : M.port src b.k := ⟨(z, U.map b.red u),hz.trans (src.naturality ..).symm⟩
  rw [← N.map.naturality, ← P.tgt.naturality]
  refine (P.top_eq w).symm.trans (congrArg Subtype.val
    (e.picks w _ _ d (c.red f) j (faces_iff.mpr ?_)))
  change projects N (P.tgt.app (U.map ..)) _
  unfold projects at *
  rw [P.tgt.naturality,N.map.naturality,O'.base.naturality,g,← s.match_x,
    (S'.forget _).naturality]

lemma Reads.trace [VNearAPI R.k] [ChartedAPI R.k] (e : Reads c P p q)
    (w : Narrow c T') (v : N.Valid) :
    Traces M N p q c.link P.fee := by
  intro b r s d x y a h k d'
  obtain ⟨u,rfl⟩ := P.cover.local_lift h.not_unit
  obtain ⟨_,f,g⟩ := e.ray u h
  rw [← (w f a).val v g k]
  exact P.eval_fee _ _ _ _

lemma Runs.flows [ChartedAPI R.k] (e : Runs c P)
    (v : M.Valid) (p : Scan D O.reed) (d : D.Stone) : Flows c := by
  intro b r
  obtain ⟨x,h⟩ := here v p r d
  obtain ⟨u,rfl⟩ := P.cover.local_lift h.not_unit
  obtain ⟨_,f,_⟩ := e.ray u r h.time h.data
  exact ⟨_,f⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
