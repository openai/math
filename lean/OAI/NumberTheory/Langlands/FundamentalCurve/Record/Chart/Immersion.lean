module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Pseudo
import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart.Spread
import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Placement.Coherence

/-!
# The record immersion lemma

For P2, standard-curve deletion. Recoloring by a possible
**coarsening** of tokens and at the same time restricting the
chart to a subfunctor does not introduce extra arrows in
the prestack presentation. Thus if the tests of a chart open
form a sieve (as they will for an invariant open),
the smaller chart presents precisely the restriction to that open.

The issue is that the coarser palette has more moves. The map
into the original prestack is still given by placement transport
on the nose; we need full faithfulness of this map.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart

open Sites CategoryTheory

variable {k : Type} [CommRing k] {κ : Cardinal.{0}} {X Y : Chart κ (Aff k)}

@[expose] public section
/-- Test of chart immersion, at a plan identifying row sets. -/
structure Immersion (s : Map X Y) (p : s.Plan) (U : Y.model.Test → Prop) : Prop where
  rows : Function.Bijective fun m : X.Move => m.thenPlace p
  inject {S} (a b : S ⟶ X.obj) : a ≫ s.run p = b ≫ s.run p → a = b
  image (y) : U y ↔ ∃ a, a ≫ s.run p = pt y
  down {y z} (f : y ⟶ z) : U z → U y

end

namespace Immersion

variable {s : Map X Y} {p : s.Plan} {U : Y.model.Test → Prop} (h : Immersion s p U)

private def pre (q) := (h.rows.2 q).choose

include h in
private theorem pre_then (q) : (h.pre q).thenPlace p = q := (h.rows.2 q).choose_spec

private theorem pre_post (q) (n) :
    h.pre (q.thenPlace n) = (h.pre q).thenPlace (h.pre (p.thenPlace n)) := by
  apply h.rows.1
  beta_reduce
  rw [pre_then]
  change _ = (h.pre q).thenPlace ((h.pre (p.thenPlace n)).thenPlace p)
  rw [pre_then]
  exact congrArg (fun x => x.thenPlace n) (h.pre_then q).symm

private theorem pre_pre (q) (m : X.Move) :
    h.pre (m.thenPlace q) = m.thenPlace (h.pre q) := by
  apply h.rows.1
  beta_reduce
  rw [pre_then]
  exact congrArg _ (h.pre_then q).symm

private abbrev coarse (n) := h.pre (p.thenPlace n)

private theorem coarse_refl :
    h.coarse (Placement.refl _) = Placement.refl _ := h.rows.1 (h.pre_then p)

private structure Lift (s : Map X Y) (p : s.Plan) (y : Y.model.Test) where
  a : y.base ⟶ X.obj
  eqn : a ≫ s.run p = pt y

private def Lift.toChoice {y} (l : Lift s p y) : Choice s (test l.a) :=
  ⟨p,pt y,l.eqn⟩

private theorem square {y z} (l : Lift s p y) (r : Lift s p z)
    {u n} (e : pt y ≫ Y.act n = u ≫ pt z) :
    l.a ≫ X.act (h.coarse n) = u ≫ r.a := by
  apply h.inject
  rw [Category.assoc, Category.assoc, ← s.run_pre]
  unfold coarse
  rw [pre_then,r.eqn,s.run_post, ← Category.assoc,l.eqn,e]

include h in
private theorem lifted {y} : Nonempty (Lift s p y) ↔ U y :=
  ⟨fun ⟨l⟩ => (h.image y).mpr ⟨l.a,l.eqn⟩, fun g => by
    obtain ⟨a,e⟩ := (h.image y).mp g; exact ⟨⟨a,e⟩⟩⟩

private structure Decoder where
  map {y z} (l : Lift s p y) (r : Lift s p z) (f : y ⟶ z) : test l.a ⟶ test r.a
  id {y} (l : Lift s p y) : map l l (𝟙 y) = 𝟙 _
  comp {y z w} (l : Lift s p y) (r : Lift s p z) (t : Lift s p w) (f : y ⟶ z) (g : z ⟶ w) :
    map l r f ≫ map r t g = map l t (f ≫ g)
  genie {y z} (l : Lift s p y) (r : Lift s p z) (u n e) :
    map l r (gen u n e) = gen (a := test l.a) (b := test r.a) u (h.coarse n) (h.square l r e)

section Partial

private structure Partial (D : Type*) where
  on : Prop
  obj : on → D

variable {D : Type*} [Category D]

@[ext] private structure Arrow (a b : Partial D) where
  down : b.on → a.on
  app (t : b.on) : a.obj (down t) ⟶ b.obj t

private instance : Category (Partial D) where
  Hom := Arrow
  id _ := ⟨id,fun _ => 𝟙 _⟩
  comp f g := ⟨f.down ∘ g.down, fun t => f.app _ ≫ g.app t⟩

private theorem iso {a b : Partial D} (f : a ⟶ b) (up : a.on → b.on)
    (j : ∀ t, IsIso (f.app t)) : IsIso f :=
  ⟨⟨up,fun t => inv (f.app (up t))⟩,
   Arrow.ext (funext fun t => IsIso.hom_inv_id (f.app (up t))),
   Arrow.ext (funext fun t => IsIso.inv_hom_id (f.app t))⟩

end Partial

private theorem decoder : Nonempty (Decoder h) := by
  let cod (y) (l : U y → Lift s p y) : Partial X.model.Test := ⟨U y,fun t => test (l t).a⟩
  let raw : RawSpread cod := {
    map := fun {y z} l r f =>
      let d := h.down (gen f.base f.move f.square : y ⟶ z)
      ⟨d, fun t => gen (a := test (l (d t)).a) (b := test (r t).a) f.base _ (h.square _ _ f.square)⟩
    id := fun {y} l => by
      refine Arrow.ext (funext fun t => ?_)
      change (gen (𝟙 _) (h.coarse (Placement.refl _)) _ : test (l t).a ⟶ _) = 𝟙 _
      simp only [coarse_refl,gen_id]
    comp := fun {y z w} l r t f g => by
      refine Arrow.ext (funext fun v => ?_)
      change gen .. ≫ gen .. = gen ..
      rw [gen_comp]
      congr 1
      exact (h.pre_post _ _).symm
    vert := fun {y z} l r _ e => by
      cases y; cases z
      cases e with
      | mk n e =>
        let i := vgen (X := Y) n e
        apply iso _ (h.down (inv i))
        intro t
        exact inferInstanceAs (IsIso (vgen _ (h.square (l (h.down i t)) (r t) e)))
  }
  obtain ⟨g,j⟩ := raw.extend (fun _ => ⟨fun t => (h.lifted.mpr t).some⟩)
  exact ⟨{
    map := fun l r f => (g.map (fun _ => l) (fun _ => r) f).app (h.lifted.mp ⟨r⟩)
    id l := by rw [g.id]; rfl
    comp l r t f v := by rw [← g.comp _ (fun _ => r)]; rfl
    genie _ _ _ _ _ := by rw [j]
  }⟩

variable {h} (d : Decoder h) (T : TransportOne s)

/-- The decoder is a right inverse, by arrow induction. -/
private theorem full {y z} (f : y ⟶ z) (l : Lift s p y) (r : Lift s p z) :
    T.send l.toChoice r.toChoice (d.map l r f) = f := by
  have step (y z u n e) (l : Lift s p y) (r : Lift s p z) :
      T.send l.toChoice r.toChoice (d.map l r (gen u n e)) = gen u n e := by
    rw [d.genie]
    exact T.send_gen _ _ _ _ _ (h.pre_then _).symm
  let rt {y z} (f : y ⟶ z) (l : Lift s p y) (r : Lift s p z) : y ⟶ z :=
    T.send l.toChoice r.toChoice (d.map l r f)
  have comp {y z w} (f : y ⟶ z) (g : z ⟶ w) l r t :
      rt f l r ≫ rt g r t = rt (f ≫ g) l t := by
    unfold rt
    erw [T.send_comp,d.comp]
  refine hom_induction (fun _ _ f => ∀ l r, rt f l r = f) step ?_ ?_ _ _ f l r
  · intro S a b n e l r
    have u : rt (vgen n e) r l = vgen n e := step ..
    apply (cancel_epi (vgen n e)).mp
    conv_lhs => lhs; rw [← u]
    rw [comp,IsIso.hom_inv_id]
    unfold rt; rw [d.id]; exact T.send_id _
  · intro y z w f g hf hg l t
    obtain ⟨r⟩ := h.lifted.mpr (h.down g (h.lifted.mp ⟨t⟩))
    rw [← comp _ _ _ r,hf,hg]

include d in
private theorem faithful {a b} (A : Choice s a) (B : Choice s b) :
    Function.Injective (T.send A B) := by
  let lift {a} (A : Choice s a) : Lift s p A.out :=
    ⟨pt a ≫ X.act (h.pre A.plan), by erw [Category.assoc, ← s.run_pre,h.pre_then]; exact A.eqn⟩
  let copy a (A : Choice s a) := test (lift A).a
  let i {a} (A : Choice s a) : a ≅ copy a A :=
    (let v := asIso (vgen (a := pt a) (h.pre A.plan) rfl); v)
  let F : Spread copy := {
    map := fun A B f => d.map (lift A) (lift B) (T.send A B f)
    id _ := by rw [T.send_id]; exact d.id _
    comp _ _ _ _ _ := by rw [d.comp,T.send_comp]
  }
  let G : Spread copy := {
    map := fun A B f => (i A).inv ≫ f ≫ (i B).hom
    id _ := by simp
    comp _ _ _ _ _ := by simp
  }
  have step {a b} (A : Choice s a) (B : Choice s b) (u m e n)
      (sq : A.plan.thenPlace n = m.thenPlace B.plan) :
      F.map A B (gen u m e) = G.map A B (gen u m e) := by
    apply (cancel_epi (i A).hom).mp
    change _ = (i A).hom ≫ (i A).inv ≫ _ ≫ (i B).hom
    rw [Iso.hom_inv_id_assoc]
    change gen .. ≫ d.map (lift A) (lift B) (T.send _ _ _) = gen .. ≫ gen ..
    erw [T.send_gen _ _ _ _ _ sq,d.genie,gen_comp,gen_comp]
    congr 1
    rw [← h.pre_post,sq,h.pre_pre]
  have compare : ∀ f, F.map A B f = G.map A B f := by
    refine F.compare G (fun _ => ⟨T.place _⟩) ?_ ?_ _ _ A B
    · intro a P hp
      apply Placement.connected Choice.plan (fun q => ⟨choice _ _ q,rfl⟩)
      rintro A B ⟨n,e⟩
      apply hp
      rw [← gen_id a (by rw [X.act_refl]; simp)]
      exact step _ _ _ _ _ _ e
    · intro _ _ _ m _ B
      exact ⟨choice s _ (m.thenPlace B.plan),step _ _ _ _ _ (.refl _) rfl⟩
  intro f g e
  have ef : F.map A B f = F.map A B g := congrArg (d.map (lift A) (lift B)) e
  rw [compare,compare] at ef
  exact (cancel_mono (i B).hom).mp ((cancel_epi (i A).inv).mp ef)

include h

public theorem bijective {a b} (A : Choice s a) (B : Choice s b) :
    Function.Bijective (T.send A B) := by
  obtain ⟨d⟩ := h.decoder
  refine ⟨faithful d T A B, fun f => ?_⟩
  let A' := choice s a p
  let B' := choice s b p
  let f' := T.cmp A' A ≫ f ≫ T.cmp B B'
  let l : Lift s p A'.out := ⟨pt a,rfl⟩
  let r : Lift s p B'.out := ⟨pt b,rfl⟩
  let g : a ⟶ b := d.map l r f'
  have e : T.send A' B' g = f' := full d T f' l r
  refine ⟨g,(cancel_mono (T.cmp B B')).mp ?_⟩
  rw [T.cmp_naturality A A',e]
  unfold f'
  rw [← Category.assoc,T.cmp_trans,T.cmp_self,Category.id_comp]

end Immersion

@[expose] public section

/-- Equivalence onto a full subcategory of the presentation. -/
structure Onto {D E : Display k} (F : DisplayMap D E) (U : E.Test → Prop) : Prop where
  map (a b : D.Test) : Function.Bijective (F.map (X := a) (Y := b))
  mem (a) : U (F.obj a)
  lift (y) : U y → ∃ (a : D.Obj y.base) (i : F.obj ⟨_,a⟩ ≅ y), baseMap i.hom = 𝟙 _

end

public theorem Immersion.onto {s : Map X Y} {p : s.Plan} {U} (h : Immersion s p U)
    (T : TransportOne s) : Onto T.push U where
  map _ _ := h.bijective T _ _
  mem a := h.down (T.cmp (T.place a) (choice s a p)) ((h.image _).mpr ⟨pt a,rfl⟩)
  lift y hy := by
    obtain ⟨x,hx⟩ := (h.image y).mp hy
    let i := asIso (T.cmp (T.place (test x)) ⟨p,pt y,hx⟩)
    exact ⟨(test x).data, i, T.base_cmp _ _⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart
