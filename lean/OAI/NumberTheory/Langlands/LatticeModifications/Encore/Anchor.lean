module
public import OAI.NumberTheory.Langlands.LatticeModifications.Encore.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Encore.Note

/-! # Anchor upgrades

Anchors on seed × spectator. Also (with full storage) any chosen
frame on an object isomorphic to a live seed.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Encore
open PIT DG Filter
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
    [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
    {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
    (q : F.Prompt L m A) (e : Performance (F.venue L m).C A)
    (k : q.Cue e.action)

variable {q e k} {a b : A} {w : Pack q a b} {u : F.room.Region → Tie e a b}

omit [Serre.Available] in
private lemma aux {S : Store} {P : S.Region → Prop} (h : ∀ᶠ r in S.tails, P r) :
    ∃ r, P r := h.exists

lemma Heard.row_piece (h : Heard e k) (x p g) :
    Active.Piece (q.row x p g) := by
  obtain ⟨t,ht⟩ := h.plays.liner.split x p g
  exact ⟨(q.c.tie _).inv ≫ₐ t ≫ₐ (q.ready.snap x p g).inv,by
    erw [Folio.Prompt.row,Mor.seq_assoc,Mor.seq_assoc (q.l.row ..),raₐ% IsoA.hom_inv,
      raₐ% ht,IsoA.hom_inv]⟩

lemma Fresh.eventually_commute (h : Fresh w) {x y} (f : Mor (q.c.F x) (q.c.F y))
    {r} (g : q.c.vault.holds r f) :
    ∀ᶠ r in F.room.tails, q.c.active.Commute f (w r).hom := by
  obtain ⟨_,_,t,j⟩ := q.c.vault.tiny f g
  exact (t.eventually_le.and h).mono fun _ k =>
    q.c.vault.commute j k.2.1 (disjoint_sdiff_self_right.mono_left k.1)

private lemma static (h : Heard e k) (x : F.seeds.Obj) (z : A) :
    ∃ (t : F.thread) (i : IsoA (q.c.F z) (q.c.F (q.c.via t)))
      (j : IsoA (e.action (F.X L m x) z) (e.action (F.X L m x) (q.c.via t))),
        q.c.vault.holds F.base i.hom ∧ k.Sees x i.hom j.hom := by
  obtain ⟨t,g⟩ := h.plays.good.clear.spans _ z
  obtain ⟨_,fw⟩ := h.supply g
  obtain ⟨u,v⟩ := h.play _ fw
  obtain ⟨_,s,p,_⟩ := aux ((v.seed x).and fw)
  exact ⟨_,_,_,q.c.vault.mono sdiff_le _ p,s⟩

lemma Heard.sits (h : Heard e k) (x z) :
    ∃ t, Nonempty (IsoA (e.action (F.X L m x) z) (F.X L m (F.plus x t))) := by
  obtain ⟨_,_,j,_⟩ := static h x z
  exact ⟨_,⟨j.trans (k.sit ..)⟩⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Anchor on acted-on seeds, simultaneously at all live packets. -/
lemma Vibrates.actor (v : Vibrates e k w u) (h : Heard e k) (x) (z) :
    ∀ᶠ r in F.room.tails, ∀ p g,
      Note (k.mod p) q.c.zip q.c.active (k.grow x p g z) (w r).hom (u r _).hom := by
  obtain ⟨t,i,j,g,s⟩ := static h x z
  let f := j.hom ≫ₐ (k.sit x t).hom
  filter_upwards [v.natural f,v.fresh.eventually_commute i.hom g,v.seed (F.plus x t)]
    with r n c d
  intro p l
  let θ := q.step x t p l
  let α := (q.c.active.wlIso (q.wire x p l) i).trans (q.c.F.iso θ)
  have sq :
      (q.Γ p).map f ≫ₐ q.row (F.plus x t) p l =
        k.grow x p l z ≫ₐ α.hom := by
    unfold f
    rw [AF.map_seq,Mor.seq_assoc,h.plays.seat,raₐ% s p l]
    rfl
  exact Note.pull h.plays.good.active sq ⟨_,α.hom_inv⟩
    ((c.wl_left _).seq_left (Active.Commute.passive_left ..))
    n (d p l)

/-- Any chosen wire frame on an isomorphic object; assumes full vault. -/
lemma Vibrates.live (v : Vibrates e k w u) (h : Heard e k)
    (full : ∀ ⦃y z⦄ (f : Mor (q.c.F y) (q.c.F z)), q.c.vault.holds ⊤ f)
    {x p} (l : F.roll.live x p) {y} (j : IsoA y (F.X L m x))
    {X} (i : IsoA (q.Γ p y) (q.c.F X)) :
    ∀ᶠ r in F.room.tails,
      Note (k.mod p) q.c.zip q.c.active i.hom (w r).hom (u r y).hom := by
  let a := i.symm.trans ((q.Γ p).iso j)
  let g := a.hom ≫ₐ q.row x p l
  have eq : (q.Γ p).map j.hom ≫ₐ q.row x p l = i.hom ≫ₐ g := by
    dsimp only [g,a,IsoA.trans_hom,IsoA.symm_hom]
    erw [Mor.seq_assoc i.inv,raₐ% IsoA.hom_inv]
    rfl
  obtain ⟨t,ht⟩ := h.row_piece x p l
  have s : Active.Piece g :=
    ⟨t ≫ₐ a.inv,by unfold g; rw [Mor.seq_assoc,raₐ% ht,IsoA.hom_inv]⟩
  filter_upwards [v.natural j.hom,v.fresh.eventually_commute g (full g),v.seed x] with r n c d
  exact Note.pull h.plays.good.active eq s c n (d p l)

end OAI.NumberTheory.Langlands.LatticeModifications.Encore
