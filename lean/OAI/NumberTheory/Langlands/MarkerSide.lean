module

public import OAI.NumberTheory.Langlands.MarkerBasic
import OAI.NumberTheory.Langlands.Mark.Register
import OAI.NumberTheory.Langlands.Port.Laws

/-!
# Localization to either side of a hub splitting

A landing or circuit gate can be implemented on a side that
contains the relevant marker wires. Thus also the gate is passive
on any port landed away from those wires.
-/

public section

namespace OAI.NumberTheory.Langlands
open Mark ArithmeticIntersections Packet
open scoped Ac Pointwise

variable {R : Arith} {W : Wires R} {M : Mega W} {r : Regs finiteKit.groupoid R}
  {A : Lab finiteKit} {z : Set Wire} {D : M.S.Bundle} {i : BPort D M.hub}

namespace Mark.Place

theorem cover_in_zone {T : Type} (p : Place T) (hz : Zone z) (hzp : p.wires ⊆ z) :
    ∃ (X : Word) (e : X.Placement), p.wires ⊆ e.range ∧ e.range ⊆ z := by
  obtain ⟨X,e,h⟩ := Word.Placement.exists_cover _ p.finite
  obtain ⟨g,hg,hg'⟩ := hz.can_move (.of_finite p.finite) e.local_range hzp
  refine ⟨X,g • e,?_⟩
  rw [Word.Placement.range_smul]
  exact ⟨fun w hw => ⟨w,h hw,hg w hw⟩,hg'⟩

theorem cover_disjoint {T : Type} (p : Place T) {s : Set Wire} (hs : Local s)
    (d : Disjoint p.wires s) :
    ∃ (X : Word) (e : X.Placement), p.wires ⊆ e.range ∧ Disjoint e.range s := by
  obtain ⟨_,hz,-,hp,hs⟩ := exists_zone (.of_finite p.finite) hs d
  obtain ⟨X,e,he,he'⟩ := p.cover_in_zone hz hp
  exact ⟨X,e,he, Set.disjoint_left.mpr (fun _ a b => hs b (he' a))⟩

end Mark.Place

namespace BlochKato

theorem MarkerLanding.land_side (m : MarkerLanding r M) (p : Place A)
    (hi : M.Side z D i) (hz : Zone z) (hp : p.wires ⊆ z) :
    ∃ k, Port.trans k i = m.land p := by
  obtain ⟨X,e,he,he'⟩ := p.cover_in_zone hz hp
  obtain ⟨k,hk⟩ := hi.land e he'
  exact ⟨((m.raw p e he).map M.m.bundleT).trans k, by rw [Port.trans_assoc, hk, m.land_raw]⟩

theorem MarkerGate.gate_place_side (m : MarkerGate r M) (p : Place A) (f : A.Gate A)
    (hi : M.Side z D i) (hz : Zone z) (hp : p.wires ⊆ z) :
    ∃ u, i.insertIso u = m.gate (p.gate f.toEquiv) := by
  obtain ⟨k,hk⟩ := m.land_side p hi hz hp
  rw [m.gate_place, ← hk, Port.insertIso_trans]
  exact ⟨_,rfl⟩

private theorem braid_insert {C : Ac} [Tensor C] {X Y Z : C} (e : IsoA (X ⊗ₒ Y) Z)
    (u : IsoA X X) :
    (Port.mk X ((tBraid Y X).trans e)).trans (.ofIso ((Port.mk Y e).insertIso u)) =
      Port.mk X ((tBraid Y X).trans e) := by
  rw [Port.trans_mk_ofIso]
  refine Port.mk_eq_mk.mpr ⟨u, ?_⟩
  simp only [IsoA.trans_hom, Mor.seq_assoc, Port.insertIso_hom]
  rw [Port.hom_insert_mk, ← Mor.seq_assoc, tBraid_nat, Mor.seq_assoc]

theorem MarkerGate.gate_place_away (m : MarkerGate r M) (p : Place A) (f : A.Gate A)
    {X : Word} (e : X.Placement) (d : Disjoint p.wires e.range) :
    (M.land e).trans (.ofIso (m.gate (p.gate f.toEquiv))) = M.land e := by
  obtain ⟨_,hz,hz',hp,he⟩ := exists_zone (.of_finite p.finite) e.local_range d
  obtain ⟨s⟩ := m.valid.split hz hz'
  obtain ⟨u,hu⟩ := m.gate_place_side p f s.sideL hz hp
  obtain ⟨k,hk⟩ := s.sideR.land e he
  rw [← hu, ← hk, Port.trans_assoc, braid_insert]

end BlochKato

namespace Mark

variable {B : Lab finiteKit} {s : Set Wire} {c : Circuit}

theorem Place.exists_relabel (p : Place A) (q : Place B) (h : p.wires = q.wires) :
    ∃ f : A.Gate B, p.relabel f = q :=
  (p.exists_trans q h).imp' (fun e => ⟨e,True.intro⟩) (fun _ => id)

theorem Place.exists_gateLab (p : Place A) (h : Moves p.wires c) :
    ∃ f : A.Gate A, p.gate f.toEquiv = c :=
  (p.exists_gate h).imp' (fun e => ⟨e,True.intro⟩) (fun _ => id)

theorem Moves.exists_gateLab (h : Moves s c) :
    ∃ (A : Lab finiteKit) (p : Place A) (f : A.Gate A),
      p.wires ⊆ s ∧ p.gate f.toEquiv = c := by
  obtain ⟨t, ht, hr, hc⟩ := h.exists_reg
  obtain ⟨A,p,rfl⟩ := hr.exists_place
  obtain ⟨f,hf⟩ := p.exists_gateLab hc
  exact ⟨A,p,f,ht,hf⟩

theorem Circuit.exists_gateLab (c : Circuit) :
    ∃ (A : Lab finiteKit) (p : Place A) (f : A.Gate A), p.gate f.toEquiv = c :=
  let ⟨_,_,hc⟩ := c.exists_moves
  let ⟨A,p,f,_,hf⟩ := hc.exists_gateLab
  ⟨A,p,f,hf⟩

end Mark

namespace BlochKato.MarkerGate

variable (m : MarkerGate r M) {c : Circuit} {s : Set Wire}

theorem gate_side (hi : M.Side z D i) (hz : Zone z) (hc : Moves z c) :
    ∃ u, i.insertIso u = m.gate c :=
  let ⟨_,p,f,hp,hf⟩ := hc.exists_gateLab
  hf ▸ m.gate_place_side p f hi hz hp

theorem gate_away {X : Word} (e : X.Placement) (hc : Moves s c) (d : Disjoint s e.range) :
    (M.land e).trans (.ofIso (m.gate c)) = M.land e :=
  let ⟨_,p,f,hp,hf⟩ := hc.exists_gateLab
  hf ▸ m.gate_place_away p f e (d.mono_left hp)

end BlochKato.MarkerGate
end OAI.NumberTheory.Langlands
