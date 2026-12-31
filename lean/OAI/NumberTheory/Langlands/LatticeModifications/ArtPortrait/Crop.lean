module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Breadth
public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Filter
public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Museum

import OAI.NumberTheory.Langlands.LatticeModifications.Tube
import OAI.NumberTheory.Langlands.AG.CoreAffine
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.Affine

/-! Realizing vertex bounds. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open AG Space _root_.CategoryTheory

open Wall Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
variable {Y : Special O} {A B : R.Alg}

private lemma witness {i : R.I} (v : ℕ) {X : Space R.k} [PerfectLocal R.p X] [Zariski X]
    (f : X ⟶ S.pole i) (a : Border R) :
    ∃ u : Subsp X, ClosedImm u.ι ∧ IsPerfect R.p u.space ∧
      ∀ {A} (x : X A), u.mem x ↔
        Within (a.width i) ((f.app x).val.v v) ((a.center i).app ()) := by
  let g := f ≫ marked.forget .. ≫ chain.vertex _ _ _ v
  let t := latSpace.tube g (toPt _ ≫ a.center i) (a.width i)
  have : Zariski t.space := zariski_saturated _ latSpace.tube_saturated
  exact ⟨t,latSpace.tube_closed _ (fun x ↦
    (vertex_within i _ _).commens.trans ((marked.isMarked (f.app x)).finite.trans
      (a.near _ _).commens.symm)),
    PerfectLocal.isPerfect _,fun _ ↦ Iff.rfl⟩

private lemma trace_vertex {i : R.I} (x : S.pole i (core R.p A)) (a : Border R) (v : ℕ) :
    Within (a.width i) (((S.pole i).map (core.proj R.p A) x).val.v v) ((a.center i).app ()) ↔
      Within (a.width i) (x.val.v v) ((a.center i).app ()) := by
  have := (isPerfect_spec R.p (core R.p A)).mpr inferInstance
  obtain ⟨u,c,p,h⟩ := witness v (ofPoint x) a
  have hx := h (𝟙 _)
  rw [ofPoint_app,map_id] at hx
  refine (h (core.proj R.p A)).symm.trans (Iff.trans ?_ hx)
  constructor
  · intro h
    have aff := c.affine.isAffine (IsAffine.spec _)
    obtain ⟨w,e⟩ := ((Space.isIso_iff_bijective _).mp (aff.isIso_coreProj R.p) A).2 ⟨_,h⟩
    have : w.val = 𝟙 _ := by
      apply core.ext R.p
      rw [Category.id_comp]
      exact congrArg u.ι.app e
    rw [← this]
    exact w.2
  · intro h
    rw [← Category.id_comp (core.proj R.p A)]
    exact u.map (core.proj R.p A) h

structure Lighting (Y : Special O) (D : Setting R) : Prop extends Exhibit Y D where
  gallery : Gallery S

namespace Lighting
variable [ChartedAPI R.k] (l : Lighting Y D) (p : Scene Y D)
include l

private lemma vertex (j : R.JAll) (a : Border R) (i : R.I) (v : ℕ) :
    Realizable R.p p.hang fun z ↦ Within (a.width i)
      (((j • (p.raw z).badge).pole.1 i).val.v v) ((a.center i).app ()) := by
  have := (l.gallery.loci p.a).qcSepScheme
  have := (l.display p).proper.qcSep
  have := (l.display p).perfect
  let g := S.coreIncl p.a ≫ S.translatePole j ≫ S.hallSlot S.pole i
  obtain ⟨s,c,pf,m⟩ := witness v (p.fixed.folio ≫ g) a
  refine ⟨s,c,pf,fun z ↦ (m _).trans ?_⟩
  dsimp only
  erw [comp_app,p.fixed.folio_publish,g.naturality,Wall.Badge.pole_smul]
  exact trace_vertex ..

lemma endpoint (j : R.JAll) (a : ℕ) :
    Realizable R.p p.hang fun z ↦ S.PoleBound (j • (p.raw z).badge).pole a := by
  have := (l.display p).perfect
  unfold PoleBound
  refine Realizable.every fun i ↦ (l.vertex p j (Border.std R a) i (S.profile i).word.length).congr ?_
  intro A z
  erw [Path.v_length]
  exact Iff.rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma vertices (j : R.JAll) (a : Border R) :
    Realizable R.p p.hang fun z ↦ Tight a (j • (p.raw z).badge) := by
  have := (l.display p).perfect
  unfold Tight
  refine Realizable.every fun i ↦ ?_
  refine (Realizable.every fun v : Fin ((S.profile i).word.length+1) ↦
    l.vertex p j a i v).congr ?_
  intro A z
  refine ⟨fun h t ↦ ?_,fun h v ↦ h v⟩
  by_cases b : t < (S.profile i).word.length
  · exact h ⟨t,by omega⟩
  · rw [Path.v_last _ t (le_of_not_gt b)]
    simpa using h ⟨(S.profile i).word.length,by omega⟩

end Lighting

lemma TightPiece.realizes {p : Scene Y D} {b : Border R} {s : Subsp p.Plate} (h : TightPiece p b s) :
    Realizes R.p p.hang (fun z ↦ Tight b (p.raw z).badge) s :=
  ⟨h.closed,h.perfect,h.mem⟩

lemma Lighting.trim [ChartedAPI R.k] [AmpleAPI] (l : Lighting Y D) (p : Scene Y D) (b : Border R) :
    ∃! s, TightPiece p b s := by
  have w : Realizable R.p p.hang (fun z ↦ Tight b (p.raw z).badge) :=
    (l.vertices p 1 b).congr (fun _ ↦ by rw [one_smul])
  obtain ⟨s,hs⟩ := w
  have := (l.display p).proper.qcSep
  exact ⟨s,⟨hs.closed,(l.display p).proper.sub hs.closed hs.perfect,hs.perfect,hs.mem⟩,
    fun _ ht ↦ le_antisymm
      (ht.realizes.le hs (publish_zarSurj _) (fun _ ↦ id))
      (hs.le ht.realizes (publish_zarSurj _) (fun _ ↦ id))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait
