module

public import OAI.NumberTheory.Langlands.LatticeModifications.Support.Power
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.ChartBuild.Permanence
import OAI.NumberTheory.Langlands.AG.AffSpace.Geometry
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.AG.StagePerfect
import OAI.NumberTheory.Langlands.AG.Gr.Pavilion
import OAI.NumberTheory.Langlands.AG.SpaceZariski

/-!
# Auxiliaries for the QP-twist requirements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support
open AG Higher Space _root_.CategoryTheory _root_.Topology
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z W T : Space k}

open Gr
variable {A G : Space k} [Gr A] [Gr G]

namespace Build

open Langlands

section
variable {P B : Space k} {g : Ac G P} {a : Ac G X}
variable {b : P ⟶ B} {j : Y ⟶ B} {j' : Z ⟶ B} {t : P ×ₛ X ⟶ Y} {t' : P ×ₛ X ⟶ Z}

set_option backward.isDefEq.respectTransparency.types false in
lemma loop [Zariski Y] [Zariski Z] (h : g.IsTwist a b j t) (q : g.IsTwist a b j' t') :
    h.map q (.id _) (.id _) ≫ q.map h (.id _) (.id _) = 𝟙 Y := by
  apply h.proj.surj.hom_ext
  apply hom_ext
  rintro R ⟨u, x⟩
  simp

def same [Zariski Y] [Zariski Z] (h : g.IsTwist a b j t) (q : g.IsTwist a b j' t') : Y ≅ Z :=
  ⟨_, _, loop h q, loop q h⟩

def spray (t : P ×ₛ X ⟶ Y) (W : Space k) : P ×ₛ (X ×ₛ W) ⟶ Y ×ₛ W where
  app z := (t.app (z.1, z.2.1), z.2.2)
  naturality φ z := Prod.ext (t.naturality φ (z.1, z.2.1)) rfl

lemma joint (h : g.IsTwist a b j t) (W : Space k) :
    g.IsTwist (a.prod (.trivial _ W)) b (prod.fst ≫ j) (spray t W) := by
  refine ⟨h.torsor, fun _ v z => Prod.ext (h.inv v (z.1, z.2.1)) rfl,
    isPullback_of_app (hom_ext fun _ z => h.pb.w_app (z.1, z.2.1)) ?_ ?_⟩
  · intro R z w e k
    have b : (z.1, z.2.1) = (w.1, w.2.1) := h.pb.app_ext e (congrArg Prod.fst k)
    have c := congrArg Prod.snd k
    have d := congrArg Prod.snd b
    exact Prod.ext e (Prod.ext d c)
  · intro R u y e
    obtain ⟨x, r⟩ := h.exists_coord u y.1 e
    exact ⟨(u, x, y.2), rfl, Prod.ext r rfl⟩

end

variable [QP G] {Q : FreeRep G} [QP Q.U]

lemma tone [AmpleAPI] [QP A] (d : Driver G A) (af : IsAffine A) :
    ∃ z : Tone d.stride Q, Nat.card z.J = Nat.card d.J := by
  have := Q.qp
  have h := Q.a.isTwist d.spin Q.torsor
  have := h.qp_affine Q.qp (QP.finiteType A) af
  exact d.tone h

variable [ChartedAPI k]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {a : Ac (G.perfection p) X}

lemma twist (xp : PerfectQP X) : Nonempty (Twist p a Q) := by
  have := Q.qp
  have := xp.qcSepScheme
  have h := (Q.a.perfection p).isTwist a (Q.torsor.after_perfection p)
  exact ⟨{ T := _
           base := _
           proj := _
           proof := h }⟩

lemma join (xp : PerfectQP X) (yp : PerfectQP Y)
    (ok : ∀ R : Twist p a Q, PerfectQP R.T)
    (R : Twist p (a.prod (.trivial _ Y)) Q) : PerfectQP R.T := by
  obtain ⟨S⟩ := twist (a := a) (Q := Q) xp
  have pq := (ok S).prod yp
  have := pq.qcSepScheme
  have := R.zar
  exact PerfectQP.of_iso (same R.proof (joint S.proof Y)) pq

variable [AmpleAPI]

omit [ChartedAPI k] [IsAlgClosed k] in
lemma plane (ι : Type) [Finite ι] : QP (AffSpace (pt k) ι) := by
  have f := AffSpace.affine_π (pt k) ι
  have s := AffSpace.smooth_π (pt k) ι
  apply QuasiProjMap.qp
  rw [show toPt _ = AffSpace.π (pt k) ι from hom_ext fun _ _ => rfl]
  exact ⟨⟨s.locallyFinitePresentation.locallyFiniteType, f.quasiCompact⟩, _,
    f.quasiAffine.relAmple_one⟩

omit [ChartedAPI k] [IsAlgClosed k] in
lemma patch {ι : Type} [Finite ι] {j : X ⟶ AffSpace (pt k) ι} (o : OpenImm j) : QP X := by
  have := plane (k := k) ι
  exact ChartBuild.qp_immersion o.immersion

lemma helper
    (pair : ∀ {Y : Space k} {s t : Set Y.Pt},
      PerfectQP Y → IsClosed s → IsClosed t → s ⊆ t → Nonempty (Pair p Y s t))
    (reflect : ∀ {X Y D : Space k} {j : X ⟶ Y} (a : D ⟶ Y),
      PerfectQP D → ClosedImm j → (∀ x, ptFn a x ∈ Set.range (ptFn j)) → ∃ b, b ≫ j = a) :
    Helper p k where
  pair := pair
  reflect := reflect
  scheme hp := by have := hp.qcSepScheme; infer_instance
  pq _ := QP.perfection p inferInstance
  prod := PerfectQP.prod
  qp := patch
  twist _ Q xp := by have := patch Q.isOpen; exact twist xp
  join := by intro _ _ _ _ _ _ Q; have := patch Q.isOpen; exact join
  tone d Q := by have := patch Q.isOpen; exact tone d

end OAI.NumberTheory.Langlands.LatticeModifications.Support.Build
