module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Helm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Pre

/-!
# Portico lifts along a running lens
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape Ordnance Portico
variable {R : Roster} {S S' : Shape R} {T : Trait S} {T' : Trait S'}
  {O : Layer S} {O' : Layer S'} {M : Model O T} {N : Model O' T'}
  {U : Space R.k} {src : U ⟶ M.space}
variable {L : Layer S} {H : Model L T} {V : Space R.k} {v : V ⟶ H.space}
  {n : ℕ} {D : Setting R}

variable {P : Arch M (.plain S' n) T' src}
  {s : Shift H v M src} {Q : Portico H N v}
  {dot : Bows S S'}
  {p : Scan D L.reed} {q : Scan D O'.reed}
  (h : Helm P Q s dot p q)
include h

lemma Helm.image {A} {x : V A} {y}
    (g : projects P.recipient ((P.pre s).tgt.app x) y) :
    projects N (Q.tgt.app x) y := by
  apply (projects_plain ..).mpr
  rw [← comp_app N.map, ← comp_app, h.reflects.tgt]
  exact g.map (lowerMap _ P.recipient h.deep)

lemma Helm.down {A} {x : V A} {y}
    (g : projects P.recipient ((P.pre s).tgt.app x) y)
    ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (red : A ⟶ CommAlgCat.of R.k K) (u : H.port v _) (i j d)
    (e : u.val.2 = V.map red x) (m : Meets dot i j)
    (hit : H.special.map.app ((H.gate v).app u) = p.pick i d)
    (data : (S'.atlas ⊤).map red y = j.x) :
    Q.top.app u = q.pick j d := by
  apply h.bows u i j d m hit
  rw [← comp_app,← pre_sp]
  rw [faces_iff]
  change projects _ ((P.pre s).tgt.app u.val.2) _
  change projects P.recipient _ _
  rw [e]
  unfold projects at *
  rw [Hom.naturality,P.recipient.map.naturality,(Layer.plain S' n).base.naturality,g,
    ← data,(S'.forget _).naturality]

variable {c : Current S S'} (r : Runs c P) (w : Paired c dot)
include r w

lemma Helm.special
    ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (u : H.port v (CommAlgCat.of R.k K)) (i d)
    (e : H.special.map.app ((H.gate v).app u) = p.pick i d) :
    ∃ j, c.star i j ∧ Q.top.app u = q.pick j d := by
  obtain ⟨j,z,k⟩ := (r.pre s).special u i ((congrArg L.spBase.app e).trans (p.base i d))
  rw [pre_sp] at k
  exact ⟨j,z,h.bows u i j d ((w z).imp_right And.right) e k⟩

lemma Helm.ray {b : Bar R} {m : Ray S b} {d} (u : V b.v.R)
    (e : Here H p m d (v.app u)) :
    ∃ m', c.link m m' ∧ Here N q m' d (Q.tgt.app u) := by
  obtain ⟨m',z,g⟩ := (r.pre s).ray u m e.time e.data
  refine ⟨m',z,(Q.base u).trans e.time,h.image g,?_⟩
  let a : H.port v b.k :=
    ⟨(⟨(_,p.pick m.i d),(H.map.naturality ..).trans e.pick⟩,_), (v.naturality ..).symm⟩
  have j := h.down g b.red a m.i m'.i d rfl ((w (c.red z)).imp_right And.right)
    rfl m'.match_x
  rw [← N.map.naturality,← Q.tgt.naturality,← j,Q.top_eq]

lemma Helm.trace [VNearAPI R.k] [ChartedAPI R.k]
    (thin : Narrow c T') (v : N.Valid) :
    Traces H N p q c.link Q.fee := by
  intro b m t d x y a e k d'
  obtain ⟨u,rfl⟩ := Q.cover.local_lift e.not_unit
  obtain ⟨_,f,g⟩ := h.ray r w u e
  rw [← (thin f a).val v g k]
  exact Q.eval_fee _ _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
