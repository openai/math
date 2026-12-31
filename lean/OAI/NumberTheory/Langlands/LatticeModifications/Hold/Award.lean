module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Tunnel

/-!
Ector carries an award through vacua.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory Emission Supply PIT Cuisine Flight
open scoped Ac Topology

namespace Hold

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {X Y Z : Face}
variable [Serre.Available.{0}]

variable {ι : Type} {C D : TriCat.{0}} {E L : Ac.{0}}
variable [Abel E] [Abel L] [Measured L]
variable {c : Rider x U m Y} {r : Sun C D ι E L} {z : AF c.G L} {A : C}

variable {v w : c.V}

def Shift (r : Sun C D ι E L) (z : AF c.G L) (e : IsoA (c.val v) (c.val w)) :=
  ∀ (P : c.V → Prop) (t : Lens c r z P) (p : P v) (q : P w),
  ∃ a : (t.bib p).obj ≅ (t.bib q).obj,
    r.map a.hom ≫ₐ (t.bib q).inc = (t.bib p).inc ≫ₐ z.map e.hom

variable {e : IsoA (c.val v) (c.val w)}

omit [Abel E] [Measured L] in
lemma Shift.symm (s : Shift r z e) : Shift r z e.symm := by
  intro P t p q
  obtain ⟨a, h⟩ := s P t q p
  refine ⟨a.symm, ?_⟩

  apply (z.iso e).hom_monic.cancel.mp
  change (r.map a.inv ≫ₐ _) ≫ₐ z.map e.hom = ((_ ≫ₐ z.map e.inv) ≫ₐ z.map e.hom)
  rw [Mor.seq_assoc, ← h, ← Mor.seq_assoc, ← Sun.map_comp, a.inv_hom_id, r.map_id, Mor.aid_seq]
  rw [Mor.seq_assoc, ← AF.map_seq, e.inv_hom, AF.map_aid, Mor.seq_aid]

lemma Ector.atWidth {i : Mor (r.read A) (z (c.val v))} (s : Ector c r z i)
    (p : c.Here v) (a : Qty) (w : c.width v = a)
    {u} (q : c.Here u) (ε : ℝ) (pos : 0 < ε) :
      ∃ t : Lens c r z (Band c a (c.width u)),
        (t.bib (w := v) ⟨p, .inl w⟩).Enters i ∧
        (t.bib (w := u) ⟨q, .inr rfl⟩).Fills ε := by
  subst a; exact s.nearly p q ε pos

lemma Ector.shift {i : Mor (r.read A) (z (c.val v))} (s : Ector c r z i)
    (p : c.Here v) (width : c.width v = c.width w) (h : Shift r z e) :
    Ector c r z (i ≫ₐ z.map e.hom) where
  monic := s.monic.seq (z.iso e).hom_monic
  nearly q _ a ε pos := by
    obtain ⟨t, ⟨j, m, n⟩, l⟩ := s.atWidth p _ width a ε pos
    obtain ⟨f, g⟩ := h _ t ⟨p, .inl width⟩ ⟨q, .inl rfl⟩
    refine ⟨t, ⟨j ≫ f.hom, ?_, ?_⟩, l⟩
    · intro u hu
      rw [Functor.map_comp, Sky.map, AF.onTri_comp]
      exact (m u hu).seq (r.into u (r.F.mapIso f)).hom_monic
    · rw [Sun.map_comp, Mor.seq_assoc, g, ← Mor.seq_assoc, n]

variable {a b : Batch c.M.N} {g : Gate c a} {h : Gate c b}

variable (r z) in
def Award (p : Sb (r.read A)) (g : Gate c a) (l : Sb (meal U c.p a)) : Prop :=
  ∃ i : Mor (r.read A) (z (c.val g.seat)),
    Ector c r z i ∧ z.sub l ≤ (i ≫ₐ z.map g.route).push p

variable {p : Sb (r.read A)} {l : Sb (meal U c.p a)} {k : Sb (meal U c.p b)}

lemma Award.via (ex : z.Exact) (f : Tape c.M a b) (cuts : (mealMap U c.p f).push l = k)
    (h : Award r z p g l) : Award r z p (g.via f) k := by
  obtain ⟨i, s, a⟩ := h
  refine ⟨i, s, ?_⟩
  dsimp only [Gate.via]
  rw [← cuts, ex.sub_push, AF.map_seq, ← Mor.seq_assoc, Mor.seq_push]
  exact Mor.push_mono _ a

lemma Award.carry (ex : z.Exact) (vg : c.Here g.seat) (wd : c.width g.seat = c.width h.seat)
    {e : IsoA (c.val g.seat) (c.val h.seat)} (s : Shift r z e)
    {f : Mor (meal U c.p a) (meal U c.p b)} (square : e.hom ≫ₐ h.route = g.route ≫ₐ f)
    (cuts : f.push l = k) (a : Award r z p g l) : Award r z p h k := by
  obtain ⟨i, t, a⟩ := a
  refine ⟨_, t.shift vg wd s, ?_⟩
  rw [← cuts, ex.sub_push, Mor.seq_assoc, ← AF.map_seq, square, AF.map_seq, ← Mor.seq_assoc, Mor.seq_push]
  exact Mor.push_mono _ a

lemma Award.weigh (ex : z.Exact) (vg : g.Good) (vh : h.Good)
    {f : Mor (meal U c.p a) (meal U c.p b)} (iso : f.IsIso)
    (j : c.hedge.Arrow g.seat h.seat) (u : c.Vacuum j.shoot)
    (square : c.map j.shoot ≫ₐ h.route = g.route ≫ₐ f)
    (cuts : f.push l = k) :
    Award r z p g l ↔ Award r z p h k := by
  have wd : c.width g.seat = c.width h.seat := by unfold Rider.width; rw [u.width]
  have d : (c.map j.shoot).IsIso := by
    refine Mor.IsIso.of_seq_left ?_ vh.2
    rw [square]
    exact vg.2.seq iso
  let e := d.iso
  have s : Shift r z e := by
    intro _ t a b
    obtain ⟨v, eq, i⟩ := t.ride a b j
    let := i u
    exact ⟨asIso v, eq⟩
  let ff := iso.iso
  change e.hom ≫ₐ h.route = g.route ≫ₐ ff.hom at square
  constructor
  · exact Award.carry ex vg.1 wd s square cuts
  · apply Award.carry (f := ff.inv) ex vh.1 wd.symm s.symm
    · apply ff.hom_monic.cancel.mp
      rw [Mor.seq_assoc, Mor.seq_assoc, ff.inv_hom, Mor.seq_aid, ← square, ← Mor.seq_assoc]
      change (e.inv ≫ₐ e.hom) ≫ₐ _ = _
      rw [e.inv_hom, Mor.aid_seq]
    · change ff.hom.push _ = _ at cuts
      rw [← cuts, ← Mor.seq_push, ff.hom_inv, Mor.aid_push]

def wager (ex : z.Exact) {s : Slab U c.p} {w : Qty}
    (good : s.GoodAt (m.station U Z) w) (p : Sb (r.read A)) : Wager c Z w where
  wins g := Award r z p g (s.k w _)
  step vg vh a b le f iso j u eq :=
    Award.weigh ex vg vh iso j u eq (good.through a b le f iso)
  via a b le f iso := Award.via ex f (good.through a b le f iso)

end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
