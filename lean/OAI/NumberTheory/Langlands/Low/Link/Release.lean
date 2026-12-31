module

public import OAI.NumberTheory.Langlands.Low.Dock
public import OAI.NumberTheory.Langlands.StorageLiberate
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.Wires.Free

/-!
# Rectangle compatibility from liberation

We deduce the product clause of the passive/active interface at width solely
from the link and ability to release active arrows by exposing a spectator.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Low.Link

open CategoryTheory.Langlands

open scoped Ac
open LatticeModifications

variable {N C D : Ac.{0}} [Tensor N]
    [Abel C] [Measured C] [Abel D] [Measured D]
    {F : AF N C} {G : AF N D} {S : Store.{0}}
    {p : Porthole F} {q : Porthole G} {ctrl : q.ten.Controller S}
    (L : Link p q ctrl)
    {X Y Z E : N}

theorem free_map_iff (f : Mor (G X) (G Y)) :
    ctrl.stored.Supports ⊥ f ↔ ∃ a, L.e.map a = f := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (L.free_iff _).mp ((ctrl.supports_graph_iff _ _).mpr h)
    change L.e.hom.wireSb g = _ at hg
    have hi : Function.Injective (L.e.hom.wireSb (X := bip X Y)) := L.e.injective
    obtain ⟨a, rfl⟩ := F.of_complement g
      (hi (by rw [L.e.hom.wireSb_inf, hg, L.e.hom.wireSb_prod]; simp [G.graphSb_inf]))
      (hi (by rw [L.e.hom.wireSb_sup, hg, L.e.hom.wireSb_prod]; simp [G.graphSb_sup]))
    exact ⟨a, G.graphSb_inj.mp ((L.e.graph _).symm.trans hg)⟩
  · rintro ⟨a, rfl⟩
    exact L.free_map a

local notation "A" => q.active

theorem add_push (e : IsoA (G (tUnit N)) (G E)) (s : Sb (F X)) :
    ((A).addIso e X).hom.push (L.e.sb s) = L.e.sb (p.cyl E s) := by
  have h := ctrl.apart (L.free s) (ctrl.stored.supports_top e.hom) disjoint_bot_left
  have g := ctrl.apart (L.free s) (ctrl.stored.supports_top e.inv) disjoint_bot_left
  have eq : (G.map (tRUnit X).inv).push (L.e.sb s) = q.cyl (tUnit N) (L.e.sb s) := by
    have a : (G.map (tRUnit X).hom).push (q.cyl (tUnit N) (L.e.sb s)) = L.e.sb s :=
      q.ten.cyl_unit _
    exact (congrArg (G.map (tRUnit X).inv).push a.symm).trans (by
      rw [← Mor.seq_push, ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.aid_push])
  change (G.map (tRUnit X).inv ≫ₐ (A).wl X e.hom).push _ = _
  rw [Mor.seq_push, eq, L.e.cyl]
  apply le_antisymm h
  have g' := Mor.push_mono ((A).wl X e.hom) g
  rw [← Mor.seq_push, ← Active.wl_seq, e.inv_hom, Active.wl_aid, Mor.aid_push] at g'
  exact g'

private theorem add_assoc (e : IsoA (G (tUnit N)) (G E))
    (a : Mor (G Y) (G Z)) (X : N) :
    (A).openR e ((A).wl X a) ≫ₐ G.map (tAssoc X Z E).hom =
      G.map (tAssoc X Y E).hom ≫ₐ (A).wl X ((A).openR e a) := by
  -- as Active.openR_wl
  rw [Active.openR_eq, Active.openR_eq, Mor.seq_assoc, Mor.seq_assoc, Active.wl_assoc,
    raₐ% Active.w_assoc, raₐ% Active.wl_assoc, ← Active.wl_seq, ← Active.wl_seq]

theorem openR_push_iff (e : IsoA (G (tUnit N)) (G E))
    (a : Mor (G X) (G Y)) (s : Sb (F X)) (t : Sb (F Y)) :
    ((A).openR e a).push (L.e.sb (p.cyl E s)) = L.e.sb (p.cyl E t) ↔
      a.push (L.e.sb s) = L.e.sb t := by
  rw [← add_push L e, ← add_push L e, ← Mor.seq_push,
    Active.openR, ← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq, Mor.seq_push]
  exact ((A).addIso e Y).hom_monic.push_injective.eq_iff

theorem map_wl (b : Mor (F Y) (F Z)) (X : N) :
    L.e.map (p.active.wl X b) = (A).wl X (L.e.map b) := by
  rw [Active.wl, Active.wl, L.e.map_seq, L.e.map_seq,
    L.e.map_wr, L.e.map_map, L.e.map_map]

variable [TauDepth C] [SemTensor C] [ProfileTensor C] {H : Gadget N C}
    (L : Link H.c.port q ctrl)

local notation "R" => H.c.port

theorem product_wl (e : IsoA (G (tUnit N)) (G E)) (a : Mor (G Y) (G Z))
    (u : Sb (H.ev X)) (v : Sb (H.ev Y)) (v' : Sb (H.ev Z))
    (he : ctrl.stored.Supports ⊥ ((A).openR e a))
    (ha : a.push (L.e.sb v) = L.e.sb v') :
    ((A).wl X a).push (L.e.sb (H.rectangle u v)) = L.e.sb (H.rectangle u v') := by
  obtain ⟨b, hb⟩ := (L.free_map_iff _).mp he
  have hv : b.push ((R).cyl E v) = (R).cyl E v' := by
    have k := (L.openR_push_iff e a v v').mpr ha
    rw [← hb, ← L.e.push] at k
    exact L.e.injective k
  have hu : ((R).active.wl X b).push (H.rectangle u ((R).cyl E v)) =
      H.rectangle u ((R).cyl E v') := by
    rw [← Active.aid_map, H.push_rectangle, Mor.aid_push, hv]
  have h := congrArg L.e.sb hu
  rw [L.e.push, map_wl, hb] at h
  rw [← L.openR_push_iff e]
  have aux (T) (w : Sb (H.ev T)) :
      (G.map (tAssoc X T E).hom).push (L.e.sb ((R).cyl E (H.rectangle u w))) =
        L.e.sb (H.rectangle u ((R).cyl E w)) :=
    ((L.e.hom.wireSb_map_push _ _).symm).trans (congrArg L.e.sb (H.assoc_rectangle u w ⊤))
  have hm : (G.map (tAssoc X Z E).hom).Monic := (G.iso _).hom_monic
  apply hm.push_injective
  rw [← Mor.seq_push, add_assoc, Mor.seq_push, aux, aux]
  exact h

theorem product_wr (e : IsoA (G (tUnit N)) (G E)) (a : Mor (G X) (G Z))
    (u : Sb (H.ev Z)) (v : Sb (H.ev Y))
    (he : ctrl.stored.Supports ⊥ ((A).openR e a))
    (ha : a.range = L.e.sb u) :
    ((A).wr a Y).push (L.e.sb (H.rectangle ⊤ v)) = L.e.sb (H.rectangle u v) := by
  have aux (T) (w : Sb (H.ev T)) :
      (G.map (tBraid T Y).hom).push (L.e.sb (H.rectangle w v)) =
        L.e.sb (H.rectangle v w) :=
    ((L.e.hom.wireSb_map_push _ _).symm).trans (congrArg L.e.sb (H.braid w v).eq)
  have hm : (G.map (tBraid Z Y).hom).Monic := (G.iso _).hom_monic
  apply hm.push_injective
  rw [← Mor.seq_push, Active.wr_braid, Mor.seq_push, aux, aux]
  refine L.product_wl e a v ⊤ u he ?_
  have : L.e.sb (⊤ : Sb (H.ev X)) = ⊤ := L.e.app_top
  rw [this, Mor.push_top, ha]

/-- Liberation gives rectangular product compatibility at this width. -/
theorem product [Wires.ExtensionKit.{0,0}] {B : Cloud}
    {H : Gadget B.N C} {d} {hd : 0 < d}
    (L : Link H.c.port (B.R.port hd) (B.R.controller d)) {X X' Y : B.N}
    (a : Mor (B.W.eval d X) (B.W.eval d X'))
    (u : Sb (H.ev X')) (v : Sb (H.ev Y)) (ha : a.range = L.e.sb u) :
    ((B.R.activeAt d).wr a Y).push (L.e.sb (H.rectangle ⊤ v)) =
      L.e.sb (H.rectangle u v) := by
  obtain ⟨t, ht, h⟩ := (B.R.storedAt d).exists_tiny a
  obtain ⟨E, hu, s, hs⟩ := B.handles t ht
  obtain ⟨i⟩ := B.W.iso_of_rank_eq (B.R.rank_unit.trans hu.symm)
  obtain ⟨e, -, he⟩ :=
    (B.R.isHandle_coeff hs d (B.W.win_full d)).liberate ((B.W.win d).iso i) ht B.S.bank_top
  rw [← B.R.tpp_wr]
  refine L.product_wr e a u v ?_ ha
  intro j k hjk
  erw [B.R.controller_move, B.R.controller_move]
  have k' : (B.R.port hd).active.openR e a = (B.R.activeAt d).openR e a := by
    change (B.R.tpp d).active.openR e a = _
    rw [Active.openR_eq, Active.openR_eq, B.R.tpp_wl, B.R.tpp_wl, B.R.tpp_wr]
  rw [k']
  exact he h hjk

end OAI.NumberTheory.Langlands.Low.Link
