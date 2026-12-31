module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.GearUp
public import OAI.CategoryTheory.Langlands.ActionRealization.DenseAction
public import OAI.NumberTheory.Langlands.CubeRotor
import all OAI.NumberTheory.Langlands.LatticeModifications.Palet.RotorGate -- clip_rk
import OAI.NumberTheory.Langlands.LatticeModifications.Socket.SocketPower
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Cost
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Toll
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Toolbelt

/-!
# Workshops and markets via power-realized palette
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander

open CategoryTheory.Langlands
open Supply Emission Costume Kiln
open scoped Ac

section
variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] {G : Palet N C} {X Y Z P : N}

private lemma fee_post
    (x : Spigot P) (e : Mor P Y) (A : G.Cut X) (f : Mor (X ⊗ₒ Y) Z) (B : G.Cut Z) :
    G.fee (x.post e) A f B = G.fee x A ((X ◁ₐ e) ≫ₐ f) B := by
  dsimp [Palet.fee, Palet.plug, Spigot.post]
  rw [wl_seq,wr_seq,Mor.seq_assoc,raₐ% tAssoc_inv_nat]

private lemma rings [RotorKit.{0,0}] (w : G.Realization) (c : w.T.Coherent) : Rings G := by
  have spec : w.T.RotorSpec G.rank (len C) :=
    ⟨G.isRank,c,w.exact,fun X Y => ((w.scales Y).len_mul X).trans (mul_comm _ _)⟩
  intro Y x y o hy
  obtain ⟨P,v,e,⟨s,r⟩,h,rfl⟩ := o
  refine ⟨h.rank,hy,?_⟩
  intro X Z A f B
  rw [fee_post]
  have he : G.fee (y.post s) A ((X ◁ₐ e) ≫ₐ f) B = G.fee y A f B := by
    rw [fee_post, ← Mor.seq_assoc, ← wl_seq, r, tMap_aid,Mor.aid_seq]
  rw [← he, ← w.clip_rk, ← w.clip_rk]
  exact (RotorKit.rotor spec h).dominates _ _ hy hy

end

variable [ActionRealization.{0}] [RotorKit.{0,0}]

theorem socket_ring_market {B : Bench} (s : Socket B) (h : s.Backlit)
    (spread : B.HasSpread) (sup : Spigot.Supply B.rank) :
    s.palet.Market ∧ Rings s.palet ∧ s.palet.counter.Workshop := by
  obtain ⟨w,c,k⟩ := s.exists_power h
  have work : s.palet.counter.Workshop := by
    rw [counter_socket]
    exact ⟨w.meter c,sup,Bench.Eye.toll_pullback h.rich spread⟩
  let z : s.palet.Realization :=
    ⟨w.T,w.scales,w.m,fun Y _ A => (k Y A).symm⟩
  refine ⟨⟨work.toMeter,?_⟩, rings z c, work⟩
  intro X Y P f p e
  simp only [Palet.map,Mor.push_top] at e
  obtain ⟨E,t,g,b⟩ := Bench.Eye.factor h.rich spread f p e
  refine ⟨E,t,g,?_⟩
  rw [counter_socket]
  exact Bench.Eye.agree_of_eq b.symm

theorem shopFloorProof : ShopFloorKit where
  floor := by
    intro K _ E s x _ r v
    obtain ⟨m,c,h⟩ := socket_ring_market _ (x.a.backlit v) x.a.spread r.supply
    exact ⟨m,c,h⟩

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
