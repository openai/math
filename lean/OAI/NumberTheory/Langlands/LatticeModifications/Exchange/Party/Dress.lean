module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party.Meter
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party.Door
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party.Flight

/-!
# Dress for the trial
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party

open Pair Rink
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M ι : Type} {x : Hall S} {y : Hall S} (g : Game x y M ι)

variable {g} [GeneralizedBooleanAlgebra M]
variable {τ : Type} [Finite τ] {dim : τ → ℕ} {p : Panel dim} {b : Budget}
  {W : Type} [AddCommGroup W] [Module ℝ W]
  {D : Course W (Box p b)} {Ω : M}
  {c : Collar W} {area n value error : ℝ} {r : Chain x ι}
  {m : BoothCuts y p} {gate : Gate (r.plain 0 r.base)}
  (h : Round g D Ω c area n value error r m gate)
  (P : Price y.cat)

def dress (_h : Round g D Ω c area n value error r m gate) (P : Price y.cat) : TicketRun x.batch y.batch ι where
  b := m.mosaic.booth b P
  tax := D.T / n ^ g.m
  cut := tilesCut m.mosaic b m.cut P
  core := tilesCut m.mosaic b m.core P
  fee := n + c.shift
  last := D.last
  plain k := pack (r.plain k)
  edge k := spinMat (r.plain k) (r.plain (k+1)) (r.edge k)
  gate := postGate (r.plain 0) r.base gate
  paid k := pack (r.paid k)
  step k := earned (r.pos k) (r.paid k) (r.plain (k+1)) (r.step k)

local notation "t" => dress h P
local notation "tiles'" => tiles m.mosaic b
local notation "cuts" => facets_fans m.mosaic b m.cut

private theorem x_dressed (calm : Calm g Ω) (l : p.Label)
    {U V} (v : Fans (rack (tiles' l)) U V)
    (test : ∀ j, TestX g Ω r (tiles' l j) (V j)) :
    xTest g.batch Ω t l U :=
  flightX_mix g Ω calm (tiles' l) v (t).plain (t).edge
    (fun j => (flightX_spin g Ω r.plain r.edge (one (tiles' l j)) (V j)).mpr (test j))

set_option backward.isDefEq.respectTransparency.types false in
private theorem y_dressed (calm : Calm g Ω) (k) :
    yTest g.batch Ω (t).cut ((t).plain k) := by
  intro u
  change p.Test at u
  let f (q) := (t).b.shape.atTerm u q
  refine flightY_mix g Ω calm (r.plain k) (fun q => (t).b.idx (f q))
    (fun q => (t).cut (f q)) ((t).b.edge u) (fun i => ?_)
  exact (flightY_spin g Ω (fun q => tiles' (f q)) (fun q => cuts (f q))
    (m.mosaic.printArrow u) (one (r.plain k i))).mpr (h.y_cut k i u)

set_option backward.isDefEq.respectTransparency.types false in
theorem dressed (tic : Ticket g.batch (t).b (D.T / n ^ g.m))
    (calm : Calm g Ω) (good : y.batch.Good) (cover : x.batch.Covers) :
    Works g.batch Ω t (n ^ g.m * value) (D.κ * area) where
  toTicket := tic
  fee_pos := h.fee
  reads s :=
    let ⟨Z,f,hf,e⟩ := h.reads s
    ⟨Z,f,encloses_tiles m.mosaic b m.core P good s f hf,e⟩
  cut s :=
    let ⟨Z,f,hf⟩ := h.cut s
    ⟨Z,f,encloses_tiles m.mosaic b m.cut P good s f hf⟩
  core l := (facets_fans m.mosaic b m.core l).le (cuts l) (fun _ => h.core _)
  battery := h.battery
  input := h.input
  ends k hk := (rack (r.plain k)).ext_out (fun i => ((h.ends k hk).false i).elim)
  complex := h.square
  maps l k a := hitsY g (tiles' l) ((t).edge k) a
    (fun j => hitsX g (r.plain k) (r.plain (k+1)) (r.edge k) _ a
      (fun z i => h.maps (Panel.entry b l j) k z i a))
  x_bare l := x_dressed h P calm l (Fans.top _) (fun _ => h.x_bare _)
  x_cut l := x_dressed h P calm l (cuts l) (fun _ => h.x_cut _)
  y_cut := y_dressed h P calm
  weight := (Finset.sum_congr rfl (fun k hk =>
    congrArg ((-1 : ℝ)^k * ·) (h.high k (Finset.mem_range.mp hk)).symm)).trans h.alternating
  step k _ := pays_earned g (r.pos k) m.mosaic b P cover (r.paid k) (r.plain (k+1))
    (r.step k) (h.step k)
  step_fee k hk := h.pos k hk

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party
