module
public import OAI.NumberTheory.Langlands.LatticeModifications.Tale.API

/-! # Smoothness via jitter -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tale
open Filter PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I D D' ι : Type} [AddCommGroup D] [AddCommGroup D']
  {M : Machine I} {R : M.Revision}
  [Serre.Available.{0}] {A : Ac.{0}} [Tensor A] {U : UFrame I}
  {s : Bench.Setting U M.bench}
  {f : Folio M D ι} {f' : Folio (M.revise R) D' ι}
  {c : s.Tinsel A} {L : Lab ι} {m : Seal.Mode}
  {a : Pan f L m c} {b : Pan f' L m c}
  (j : (pin f U).hedge.Includes (pin f' U).hedge)
  (k : (relief (pin f U).eff).Map (relief (pin f' U).eff))

local notation "F" => pin f U
local notation "F'" => pin f' U
local notation "J" => j.graph.box k

lemma bank (h : a.Ready) : (F).room.Bank (F).base :=
  (U.store_bank _ _).mpr h.plays.op.bank

variable (a)

lemma sees_seq {x} {y z w : A} {u : Mor (c.F y) (c.F z)} {v : Mor _ (c.F w)} {l m}
    (h : a.cue.Sees x u l) (i : a.cue.Sees x v m) :
    a.cue.Sees x (u ≫ₐ v) (l ≫ₐ m) := by
  intro p e
  rw [AF.map_seq,Mor.seq_assoc,i p e,raₐ% h p e,Active.wl_seq]

lemma sees_inv {x} {y z : A} {u : IsoA (c.F y) (c.F z)} {l : IsoA _ _}
    (h : a.cue.Sees x u.hom l.hom) : a.cue.Sees x u.inv l.inv := by
  intro p e
  apply ((a.prompt.Γ p).map_isIso l.hom_isIso).cancel_left.mp
  erw [← raₐ% AF.map_seq,IsoA.hom_inv,AF.map_aid,Mor.aid_seq,
    raₐ% h p e, ← Active.wl_seq, IsoA.hom_inv, Active.wl_aid, Mor.seq_aid]

variable {a}

omit [Serre.Available] in
private lemma aux (S : Store) {P : S.Region → Prop} (h : ∀ᶠ r in S.tails, P r) : ∃ r, P r :=
  h.exists

lemma smooth_of (h : a.Ready) (y : b.Ready)
    (maps : ∀ (x) {p q} (z : Mor p q),
      (wheel a b j k).link x (a.e.action.map (aid _) z) (b.e.action.map (aid _) z)) :
    (wheel a b j k).Smooth c.via := by
  classical
  refine ⟨maps, ?_, ?_⟩
  · rintro x p q r _ _ _ _ ⟨u,hu,i,l⟩ ⟨v,hv,m,n⟩
    exact ⟨u ≫ₐ v,(c.vault.bank _).seq hu hv,sees_seq a i m,sees_seq b l n⟩
  intro x z g g' p
  have q : c.Good := h.plays.good
  obtain ⟨t,e⟩ := q.clear.spans _ p
  have get (r : (F).room.Region) : ∃ i : IsoA (c.F p) (c.F (c.via t)),
      (F).room.Tiny r → c.vault.holds ((F).base \ r) i.hom ∧
        c.vault.holds ((F).base \ r) i.inv := by
    by_cases hr : (F).room.Tiny r
    · obtain ⟨i,h⟩ := q.clear.deep.iso ((bank h).sdiff hr) e
      exact ⟨i,fun _ => h⟩
    · obtain ⟨i,-⟩ := q.clear.deep.iso (bank h) e
      exact ⟨i,fun h => (hr h).elim⟩
  choose i hi using get
  obtain ⟨u,d,l⟩ := h.jitter i ((F).room.eventually_tiny.mono hi)
  have sub : (F).base ≤ (F').base := j.region
  obtain ⟨v,d',l'⟩ := y.jitter i ((F).room.eventually_tiny.mono fun r hr =>
    ⟨c.vault.mono (sdiff_le_sdiff_right sub) _ (hi r hr).1,
      c.vault.mono (sdiff_le_sdiff_right sub) _ (hi r hr).2⟩)
  obtain ⟨r,hr,⟨m,n⟩,⟨hx,hx'⟩,hz,hz'⟩ :=
    aux _ ((F).room.eventually_tiny.and (((d g).and (d' g')).and
      (((l x).and (l' ((J).obj x))).and ((l z).and (l' ((J).obj z))))))
  obtain ⟨h,w⟩ := hi r hr
  exact ⟨_,
    ⟨_,_,⟨_,c.vault.mono sdiff_le _ h,hx,hx'⟩,
      ⟨_,c.vault.mono sdiff_le _ w,sees_inv a hx,sees_inv b hx'⟩⟩,
    ⟨_,_,⟨_,c.vault.mono sdiff_le _ h,hz,hz'⟩,
      ⟨_,c.vault.mono sdiff_le _ w,sees_inv a hz,sees_inv b hz'⟩⟩,
    m,n⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Tale
