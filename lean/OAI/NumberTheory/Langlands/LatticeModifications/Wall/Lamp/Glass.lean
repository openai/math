module

public import OAI.NumberTheory.Langlands.AG.EO.Descent
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Together
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Raw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Palm

/-!
# High node over the raw special fiber and high palette
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open _root_.CategoryTheory AG Space Ordnance Mint Portico
variable {R : Roster} [ReelBase R] {S S' : Shape R} {A : Ordnance S} {B : Ordnance S'}
  {q r : Eon} {a a' : ℕ} {lo : q.Valid S' a} {hi : r.Valid S a'} {i : R.I}
  {M : Model (.plain S r.l) A.T} {N : Node R.k}

structure Glass (hi : r.Valid S a') (i : R.I) (M : Model (.plain S r.l) A.T)
    (N : Node R.k) where
  view : N.Map (hi.node i Unit)
  strict : view.Strict
  w : N.space ⟶ M.special.space
  map : GD.Map N.gd M.special.gd w
  square : Together (map.trans M.special.baseMap) (hi.grounded i view)

namespace Glass
variable (G : Glass hi i M N)
  {U : Space R.k} {src : U ⟶ M.space} (P : Arch M (.plain S' q.l) B.T src)

def slit := N.fromRestrict (pb.fst G.w P.roof.src)

def belt : GD.Map (N.restrict (G.slit P).f).gd (M.foyer src) (pb.snd G.w (M.gate src)) :=
  ((G.slit P).map.trans G.map).lift _ (pb.condition ..).symm

lemma belt_square :
    Together ((G.slit P).map.trans G.map) ((G.belt P).trans P.roof.forget) :=
  ⟨pb.condition ..,rfl⟩

def high := (G.slit P).trans G.view

lemma strict_high : (G.high P).Strict :=
  Node.Map.Strict.trans (by rfl) G.strict

def right := (G.belt P).trans (rawRight P)

lemma left :
    Together ((G.belt P).trans (rawLeft P)) (hi.grounded i (G.high P)) :=
  ((G.belt_square P).symm.post M.special.baseMap).trans
    (G.square.pre (G.slit P).map)

variable {G P} {dot : ∀ {C : R.Alg}, Badge S' C → Badge S C → Prop} {m : ℤ}

@[instance_reducible] def roof (p : lo.Palm hi i dot m (G.high P) (G.right P)) : N.Roof (lo.node i Unit) :=
  ⟨_, (G.slit P).f, EO.zarFst _ P.gate_surj, p.low⟩
end Glass
end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
