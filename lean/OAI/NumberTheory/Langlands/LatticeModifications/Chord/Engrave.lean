module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.MarkTrace
import OAI.NumberTheory.Langlands.BUP.SendD

/-!
# Send an enhanced chord to the quotient, including the whole-segment arrow
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

set_option backward.isDefEq.lazyProjDelta false

open _root_.Filter CategoryTheory DG Collapse Reel

private lemma first {C D : DGCat.{0}} {F : C ⟶ (shape ⤇ C)} {G : D ⟶ (shape ⤇ D)}
    {P : C ⟶ D} (e : F ≫ P.diag shape = P ≫ G) :
    (F ≫ initial C) ≫ P = P ≫ G ≫ initial D := by
  unfold initial
  rw [Category.assoc, ← DMap.diag_vert, ← Category.assoc, e, Category.assoc]

variable {J : Type} {U : UFrame J}
section
variable {C : DGCat.{0}} [Stable C]
  {K : BUP U (fun _ => C)}
  {F : C ⟶ (shape ⤇ C)} {G : K.cat ⟶ (shape ⤇ K.cat)}

lemma tie (v : K.ViaD K shape id (fun _ => F) G)
    {P : C ⟶ K.cat} (h : K.Exec (fun _ => 𝟙 C) P) :
    F ≫ P.diag shape = P ≫ G := by
  refine ((h.diag shape).pre F).unique ?_
  simpa only [DMap.diag_id, Category.comp_id, Category.id_comp] using v.after h

end

structure Durable {D : J → DGCat.{0}} (K : BUP U D) : Prop where
  bulk {x y} : (∀ i, x i ≅ y i) → K.Bulk x → K.Bulk y
  neg {x y} : (∀ᶠ i in U.f, Nonempty (x i ≅ y i)) → K.Neg x → K.Neg y

lemma catalog_durable {ι : Type} {L : Lab ι} (B : Lab.Catalog U L) :
    Durable B.bup where
  bulk {x y} e b := by
    change B.Bulk L.base y
    change B.Bulk L.base x at b
    obtain ⟨a, d, h⟩ := b.band
    obtain ⟨k, m⟩ := b.mass
    refine ⟨⟨a, d, h.mono (fun i f => ?_)⟩, k, m.mono (fun i f => ?_)⟩
    · exact ⟨(B.basePrice i).high_iso f.1 (e i), (B.basePrice i).low_iso f.2 (e i)⟩
    · rwa [← B.bid_iso L.base (e i)]
  neg {x y} e b := by
    change B.Neg L.base y
    change B.Neg L.base x at b
    exact Filter.Tendsto.congr' (e.mono fun i v =>
      congrArg _ (B.bid_iso _ v.some)) b

variable {D : J → DGCat.{0}} [∀ i, Stable (D i)] {K : BUP U D}
    {S : ∀ i, Streak (D i)} {F : ∀ i, D i ⟶ (shape ⤇ D i)}

open Limits in
lemma Durable.thin (d : Durable K) (v : K.Valid) : K.Thin := by
  have := v.pre_stable
  intro x e
  have z := v.verdier.isZero_iff.mp (K.q.h.map_isZero (isZero_zero _))
  exact d.neg (e.mono fun i f => ⟨((K.eval i).h.map_isZero (isZero_zero _)).iso f⟩) z

def Linkage {A B : DGCat.{0}} (X : Streak A) (Y : Streak B) (P : A.Obj ⥤ B.Obj) : Prop :=
  ∀ ⦃G : Graph⦄ (x : G.Rep A.Obj), ((X.on x).post P).Tracks (Y.on (x.post P))

structure Publishes (K : BUP U D) (F : ∀ i, D i ⟶ (shape ⤇ D i))
    (S : ∀ i, Streak (D i)) (T : Streak K.cat) : Prop where
  viaD : ∃ G, K.ViaD K shape id F G ∧ Reel T.toRay G
  via (t) : K.Via K id (fun i => DMap.mk ((S i).obj t)) (DMap.mk (T.obj t))
  trace : Mark.Trace K (fun i => (S i).mark) T.mark
  pre : ∃ X, Linkage X T K.promote.h ∧ ∀ i, Linkage X (S i) (K.small i).h

lemma engrave (valid : K.Valid) (d : Durable K)
    (f : ∀ i, Reel (S i).toRay (F i))
    (grants : ∀ t, K.Admits K id (fun i => DMap.mk ((S i).obj t))) :
    ∃ T, Publishes K F S T := by
  have eqn t : (fun i => F i ≫ (vert _ (K := shape) t).arr) =
      (fun i => DMap.mk ((S i).obj t)) := funext (fun i => (f i).shot t)
  have a (t : I) : K.Admits K id (fun i => F i ≫ (vert _ (K := shape) t).arr) := by
    erw [eqn]
    exact grants t
  let ℓ (t : I) (i) (w) : (F i ≫ (vert _ (K := shape) t).arr).obj w ≅ ((F i).obj w).ob t :=
    DMap.objComp _ _ _ ≪≫ (vert _ (K := shape) t).hArr.app _
  have a' : K.AdmitsD K shape id F :=
    { bulk := fun x h t => d.bulk (fun i => ℓ t i _) ((a t).bulk x h)
      neg := fun x h n t => d.neg (Eventually.of_forall fun i => ⟨ℓ t i _⟩) ((a t).neg x h n) }
  obtain ⟨G, v⟩ : ∃ G, K.ViaD K shape id F G := ⟨_, a'.via valid valid⟩
  obtain ⟨b, sm, q⟩ := id v
  have a : b ≫ initial _ = 𝟙 _ := by
    refine K.small_ext (fun i => (first (sm i)).trans ?_)
    rw [(f i).start, Category.comp_id, Category.id_comp]
  obtain ⟨X, x⟩ := Reel.streak b a
  have c : G ≫ initial _ = 𝟙 _ := by
    apply valid.promote_cancel
    rw [← first q, a, Category.id_comp, Category.comp_id]
  obtain ⟨T, t⟩ := Reel.streak G c
  have d : X.mark.Backs T.mark K.q.h := (X.mark.backsMap_mk T.mark K.q).mp (x.backs t _ q)
  have e (i) : X.mark.Backs (S i).mark (K.eval i).h :=
    Mark.Backs.ofIso (x.backs (f i) _ (sm i)) (K.eval i).hArr
  exact ⟨T,
    { viaD := ⟨G, v, t⟩
      via := fun r => by
        have k := v.atV r
        erw [eqn, t.shot] at k
        exact k
      trace := fun z => ⟨_, X.mark.arrow z, d z, Eventually.of_forall (fun i => e i z)⟩
      pre := ⟨X, fun _ => x.tracks t _ q, fun i _ => x.tracks (f i) _ (sm i)⟩ }⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Chord
