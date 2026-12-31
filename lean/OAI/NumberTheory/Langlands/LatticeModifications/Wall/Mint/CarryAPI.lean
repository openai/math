module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.EAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Window.Square

/-! # Carrying vouchers -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
open AG Counter

variable (G : Ground)
  [ChowBM G.k] [Biv (Space G.k)] [ChowCharge G.k]

class CarryAPI : Prop extends TunnelAPI G, EAPI G.k where
  carry {IS : Type} [Fintype IS] [DecidableEq IS] {S : Shape (.mk G IS)}
    {IT : Type} [Fintype IT] [DecidableEq IT] {T : Shape (.mk G IT)}
    {σ τ : Type} [Finite σ] [Finite τ] {P : Counter S σ} {Q : Counter T τ} {X Y : Node G.k}
    {w : Window X P} {v : Window Y Q} {c : Y.Roof X} {f : P.Map Q} {s j α}
    (h : w.Voucher s j α)
    (e : w.Square v c f) (g : f.Good) (p : P.Healthy) (q : Q.Healthy) :
    v.Voucher ((g.deskHom q).script s) j (c.pull α)
  along {IS : Type} [Fintype IS] [DecidableEq IS] {S : Shape (.mk G IS)}
    {σ : Type} [Finite σ] {P Q : Counter S σ} {X Y : Node G.k}
    {w : Window X P} {v : Window Y Q} {u : Y.Map X} {f : P.Refine Q} {s j α}
    (h : w.Voucher s j α)
    (e : w.Along v u f) (n : f.Nice) (g : f.toMap.Good) (p : P.Healthy) (q : Q.Healthy) :
    v.Voucher ((g.deskHom q).script s) j (u.pull α)

alias Window.Voucher.carry := CarryAPI.carry
alias Window.Voucher.along := CarryAPI.along

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [CarryAPI R.toGround]
  {S : Shape R} {σ : Type} [Finite σ] {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City S σ T} [C.Flourishes]

lemma City.Move.carry {a b} {i : C.cells a} {j : C.cells b} (f : C.Move i j)
    {s n α} (h : C.Voucher i s n α) :
    C.Voucher j (f.script s) n ((T.step f.le).pull α) :=
  CarryAPI.along h f.along f.nice f.good (C.healthy _) (C.healthy _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
