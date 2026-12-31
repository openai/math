module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Court.AuditCape
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Shuttle
import OAI.NumberTheory.Langlands.BUP.Via
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookArrow
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.BUP.Send

/-!
# Deferral of a paid leg

We need arrows on deferred venues in two cases:

1. Two venues on the same cone; paying leg across the whole cone.
   Defer both to a common face. Proof follows `Lab.Venue.Shuttle`,
   using phase control from a leg in the interior.
2. Target venue already over the face. Defer both to the face;
   this is `Lab.Venue.Shuttle` itself.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Court
open DG _root_.CategoryTheory Lab Venue _root_.Filter

lemma obj_square {A B C D : DGCat.{0}} {G : A ⟶ B} {f : A ⟶ C}
    {H : C ⟶ D} {g : B ⟶ D} (e : f ≫ H = G ≫ g)
    {x y} (i : Nonempty (G.obj x ≅ y)) : Nonempty (H.obj (f.obj x) ≅ g.obj y) := by
  refine ⟨(DMap.objComp _ _ _).symm ≪≫ ?_⟩
  rw [e]
  exact DMap.objComp _ _ _ ≪≫ g.h.mapIso i.some

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
  {z : ι → ℂ} {k r : ℝ}

lemma offers {V W : Venue L} {x : V.C.Obj → ℂ} {y : W.C.Obj → ℂ}
    (v : Cape V L (.id ι) x z k) (w : Cape W L (.id ι) y z k)
    {F} (g : V.Leg W L (.id ι) (.id ι) F r)
    (pay : F.collect r y = x) :
    (seat V z x).Offers (seat W z y) F r :=
  ⟨g.shows v.license.toStaffed w.license.toStaffed v.tube,
    (F.collect_eq_iff_forall _ _ g.pos.ne').mp pay⟩

abbrev lateSeat (V : Venue M) (L : Lab ι) (p : Route ι κ) (x : V.C.Obj → ℂ) (z : ι → ℂ) :=
  seat (V.defer L p) z (V.late L p x)

variable [BookLaw] [Price.InitialAPI]
  {V : Venue M} {p : Route ι κ} {x : V.C.Obj → ℂ}

/-- Paying leg on whole cone; defer both sides to a common face. -/
theorem same_cross {W : Venue M} {y : W.C.Obj → ℂ}
    (v : Cape V L p x z k) (w : Cape W L p y z k)
    {G} (g : V.Leg W M (.id κ) (.id κ) G r)
    (pay : G.collect r y = x) :
    ∃ H, (lateSeat V L p x z).Offers (lateSeat W L p y z) H r ∧
      V.delay L p ≫ H = G ≫ W.delay L p := by
  let B := V.deferCat L p
  let D := W.deferCat L p
  have sent {a} (ha : a ∈ L.ctube) : B.Send D id (fun _ => G) a a r :=
    .of_quotes tendsto_id g.pos tendsto_const_nhds
      (Eventually.of_forall fun _ => mul_comm 1 r)
      (Eventually.of_forall fun _ => g (v.license.safe.maps_closed ha))
  have band : B.SendBand D id (fun _ => G) :=
    .of_sends tendsto_id (Eventually.of_forall fun _ =>
      g.base.coarse v.license.bench w.license.bench
        (M.tube_subset_ctube M.base_mem) M.base_mem M.base_mem M.base_mem)
  let H := B.bup.send D.bup id (fun _ => G)
  have b := v.stock.inPrint
  have d := w.stock.inPrint
  have hz := L.tube_subset_ctube v.tube
  have via := (sent hz).via b d hz v.tube band
  refine ⟨H,offers v.defer w.defer (fun _ ha => (sent ha).quotes b d ha ha via) ?_,?_⟩
  · exact via.collect b.valid d.valid (v.through.defer.summable b) (w.through.defer.summable d)
      tendsto_id g.pos.ne' tendsto_const_nhds
      (Eventually.of_forall fun _ => (G.collect_eq_iff _ _ g.pos.ne').mp pay)
  · apply (via.after (V.exec_delay L p)).unique
    refine Eq.ndrec ((W.exec_delay L p).pre G)
      (motive := fun f => D.bup.Exec f _) (funext fun _ => ?_)
    exact (Category.comp_id G).trans (Category.id_comp G).symm

/-- Paying leg to venue on the face; defer both sides there. -/
theorem face_cross {W : Venue L} {y : W.C.Obj → ℂ}
    (v : Cape V L p x z k) (w : Cape W L (.id ι) y z k)
    {G} (g : V.Leg W L p (.id ι) G r)
    (pay : G.collect r y = x) :
    ∃ H, (lateSeat V L p x z).Offers (lateSeat W L (.id ι) y z) H r ∧
      V.delay L p ≫ H = G ≫ W.delay L (.id ι) := by
  have s := w.license.toStaffed
  exact ⟨_, offers v.defer w.defer (g.shuttle v.license s) (by
    rw [g.collect_shuttle v.license s w.through, pay]),
    g.delay_shuttle v.license s⟩

/-- Zigzag: paying leg into a face venue, paying leg across whole cone.
Match the first target directly with the deferral of the second target,
via deferrals of the first target and the common source. -/
theorem zigzag {W : Venue M} {B : Venue L} {y : W.C.Obj → ℂ} {u : B.C.Obj → ℂ}
    (v : Cape V L p x z k) (w : Cape W L p y z k) (b : Cape B L (.id ι) u z k)
    (c : (B.P.price z).Complete)
    {F} (f : V.Leg B L p (.id ι) F 1) (payF : F.collect 1 u = x)
    {G} (g : V.Leg W M (.id κ) (.id κ) G 1) (payG : G.collect 1 y = x)
    {X Y Z} (i : Nonempty (F.obj X ≅ Y)) (j : Nonempty (G.obj X ≅ Z)) :
    Knot.Match k (seat B z u) Y (lateSeat W L p y z) ((W.delay L p).obj Z) := by
  obtain ⟨_,a,e⟩ := face_cross v b f payF
  obtain ⟨_,a',e'⟩ := same_cross v w g payG
  refine (Knot.Match.step (b.good c) b.good_defer _
    (offers b b.defer b.license.leg (b.license.collect b.through)) _ _ (Iso.refl _)).trans ?_
  exact (Knot.Match.step v.good_defer b.good_defer _ a _ _ (obj_square e i).some).symm.trans
    (.step v.good_defer w.good_defer _ a' _ _ (obj_square e' j).some)

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Court
