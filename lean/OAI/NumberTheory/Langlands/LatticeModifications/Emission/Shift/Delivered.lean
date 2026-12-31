module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Delivery

/-!
# Comparing deliveries
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {D : Depot K}
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {β : TempoBand U} {γ : TempoBand V}
variable {A : S.Patch} {B : T.Patch} {g F : Face}

variable {i : S.Pad U} {j : T.Pad V} {a : ℝ}

namespace Shift
section
variable {I' J' : Type} {U' : UFrame I'} {V' : UFrame J'}
  {f : U'.Reindex U} {e : V'.Reindex V} {b' : U'.Branch V'}
  {k' : Shift (x.pull f) b' (y.pull e)} {t : Tempo U'} {v : Tempo V'}

lemma Boarded.piece {n} (d : k.Boarded B i n)
    (feed : k.Feeds f e k') (sy : i.tempo.Sync f t) :
    k'.Boarded (B.pull e) (i.piece f t) (n.pull e) := by
  have cs : (i.roll b n).card.Sync e ((i.piece f t).roll b' (n.pull e)).card :=
    ⟨sy.roll feed.bridges,rfl,rfl⟩
  exact ⟨(Theme.Patch.ok_reindex e (Deck.sync_singleton cs)).mp d.ok,
    feed.links f.tendsto d.links⟩

lemma Delivers.piece [Theme.GrowLaw] [CableKit] {u : ℝ} (l : D.Law)
    (h : k.Delivers p q s B g F i j a) (feed : k.Feeds f e k')
    (si : i.tempo.Sync f t) (sj : j.tempo.Sync e v)
    (h' : k'.Delivers (p.pull f) (q.pull e) s (B.pull e) g F (i.piece f t) (j.piece e v) u) :
    CommSq (D.dispatch k B g F i j) (D.echo x f g i.data) (D.echo y e g j.data)
      (D.dispatch k' (B.pull e) g F (i.piece f t) (j.piece e v)) := by
  have d := h.board
  have d' := d.piece feed si
  rw [h.eq l d,h'.eq l d']
  refine CommSq.horiz_comp (l.chain.again feed (h.air d) (h'.air d')) ?_
  obtain ⟨γ,w⟩ := h.wall
  obtain ⟨γ',w'⟩ := h'.wall
  have r : y.Reunion e γ γ' q s B (B.pull e) g F :=
    ⟨w.ground,w'.ground,by intro _ _ _ o; exact o⟩
  exact r.walk l (h.fits d w) (si.roll feed.bridges) w'.time
    w.fits sj w'.fits.in_time w.le w'.le

end

variable {L : Type} {W : UFrame L} {I' J' : L → Type}
  {U' : ∀ h, UFrame (I' h)} {V' : ∀ h, UFrame (J' h)}
  {f : (W.bind U').Reindex U} {e : (W.bind V').Reindex V}
  {b' : ∀ h, (U' h).Branch (V' h)}
  {k' : ∀ h, Shift (x.pull (f.piece h)) (b' h) (y.pull (e.piece h))}
  {t : ∀ h, Tempo (U' h)} {v : ∀ h, Tempo (V' h)}

lemma Links.pieces {m n} (d : k.Links m n)
    (feed : ∀ᶠ h in W.f, k.Feeds (f.piece h) (e.piece h) (k' h)) :
    ∀ᶠ h in W.f, (k' h).Links (m.pull (f.piece h)) (n.pull (e.piece h)) := by
  filter_upwards [feed,(W.eventually_bind.mp (e.tendsto.eventually d.tray)),
    (W.eventually_bind.mp (f.tendsto.eventually d.reel))] with h g st sr
  refine ⟨?_,?_⟩
  · filter_upwards [st] with j t
    change _ = (m (b.base (e.piece h j))).tray at t
    rw [g.bridges.base] at t
    exact t
  filter_upwards [sr,g.feeds] with i r gi u ha
  exact gi.reel _ _ _ (r u ha)

lemma Boarded.pieces {n} (d : k.Boarded B i n)
    (feed : ∀ᶠ h in W.f, k.Feeds (f.piece h) (e.piece h) (k' h))
    (si : ∀ᶠ h in W.f, i.tempo.Sync (f.piece h) (t h)) :
    ∀ᶠ h in W.f, (k' h).Boarded (B.pull (e.piece h))
      (i.piece (f.piece h) (t h)) (n.pull (e.piece h)) := by
  have sy : ∀ᶠ h in W.f, Deck.Sync (e.piece h) {(i.roll b n).card}
      {((i.piece (f.piece h) (t h)).roll (b' h) (n.pull (e.piece h))).card} :=
    (feed.and si).mono fun _ w => Deck.sync_singleton ⟨w.2.roll w.1.bridges,rfl,rfl⟩
  filter_upwards [(Theme.Patch.ok_sample e sy).mp d.ok,d.links.pieces feed] with h u v
  exact ⟨u,v⟩

open Lab
variable [Price.InitialAPI] {u : L → ℝ}

lemma Air.pieces (l : D.Law) {m n} (h : k.Air p q s g m n a)
    (ci : W.CI) (bij₀ : Function.Bijective f) (bij : Function.Bijective e)
    (feed : ∀ᶠ h in W.f, k.Feeds (f.piece h) (e.piece h) (k' h))
    (cost : PosRate W u)
    (rows : ∀ᶠ h in W.f, (k' h).Air (p.pull (f.piece h)) (q.pull (e.piece h)) s g
      (m.pull (f.piece h)) (n.pull (e.piece h)) (u h)) :
    Slab W (D.crowd x f g m).A (D.crowd y e g n).A (D.emit k g m n)
      (D.scan x f g m) (D.scan y e g n)
      (fun h => D.emit (k' h) g (m.pull (f.piece h)) (n.pull (e.piece h))) := by
  refine ⟨?_, (l.hear.air ci bij₀ bij cost h feed rows).w⟩
  have c := Depot.crowd_stock l.toBasicLaw ci (rows.mono fun _ t => t.src)
  have d := Depot.crowd_stock l.toBasicLaw ci (rows.mono fun _ t => t.tgt)
  exact (Window.id ..).cheap c d cost.choose_spec.2 (rows.mono fun _ t => l.air.passport t)

lemma Delivers.pieces [Theme.GrowLaw] [CableKit] [BookLaw] (l : D.Law)
    (h : k.Delivers p q s B g F i j a)
    (ci : W.CI) (bij₀ : Function.Bijective f) (bij : Function.Bijective e)
    (feed : ∀ᶠ h in W.f, k.Feeds (f.piece h) (e.piece h) (k' h))
    (si : ∀ᶠ h in W.f, i.tempo.Sync (f.piece h) (t h))
    (sj : ∀ᶠ h in W.f, j.tempo.Sync (e.piece h) (v h))
    (cost : PosRate W u)
    (rows : ∀ᶠ h in W.f, (k' h).Delivers (p.pull (f.piece h)) (q.pull (e.piece h)) s
      (B.pull (e.piece h)) g F (i.piece (f.piece h) (t h)) (j.piece (e.piece h) (v h)) (u h)) :
    Slab W (D.crowd x f g i.data).A (D.crowd y e g j.data).A (D.dispatch k B g F i j)
      (D.scan x f g i.data) (D.scan y e g j.data)
      (fun h => D.dispatch (k' h) (B.pull (e.piece h)) g F
        (i.piece (f.piece h) (t h)) (j.piece (e.piece h) (v h))) := by
  have d := h.board
  have ds := d.pieces feed si
  have first := (h.air d).pieces l ci bij₀ bij feed cost ((rows.and ds).mono fun _ t => t.1.air t.2)
  obtain ⟨γ,w⟩ := h.wall
  obtain ⟨γ',w'⟩ := W.eventually_exists.mp (rows.mono fun _ t => t.wall)
  have fest : y.Festival e γ γ' q s B g F :=
    ⟨ci,bij,w.ground,w'.mono fun _ t => t.ground⟩
  have wi : Waves e γ' (i.tempo.roll b) (fun h => (t h).roll (b' h)) :=
    ((si.and feed).and w').mono fun _ h => ⟨h.1.1.roll h.1.2.bridges,h.2.time⟩
  have wj : Waves e γ' j.tempo v := (sj.and w').mono fun _ h => ⟨h.1,h.2.fits.in_time⟩
  have last := fest.walk l (h.fits d w) wi w.fits wj w.le (w'.mono fun _ t => t.le)
  rw [h.eq l d]
  refine (first.comp last).congr ?_
  filter_upwards [rows,ds] with i t s
  exact (t.eq l s).symm

end Shift
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
