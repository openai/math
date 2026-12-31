module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Assay.Token
import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Gloss
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest
import OAI.NumberTheory.Langlands.DoorPay

/-!
# Reading a vanishing cut at a Pearl via its own positive word

A step in interpreting
the Exchange statement on width operands also used to read contact.
This file needs hardly any station qualifications; further
credentials will be needed for arithmetic authenticity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WVertex

open Supply PIT
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

-- A plate paid at a one-term packet through a penny receipt:
-- the `orient` map amounts to the simple braid, the insertion does
-- nothing, the single summand contributes the whole payment.

section

variable {I : Type} {M : Machine I} {a : Lamps M}
    (P : Plate a) (i : I)

private lemma penny_signed (A : Tokens) :
    P.signed i A (Slip.penny M i A) = P.cut i A := by
  erw [Plate.signed, Slip.penny_map, Bench.Eye.map_aid, Mor.aid_push]
  rfl

-- Auxiliary equality with cast across potentially different grades.
private lemma penny_aux (t : Atom (M.N i) Grade)
    (A : Tokens) (h : deg A = t.g) :
    P.atom i t (Slip.penny M i (word t)) =
      ((a i).eval.map ((tBraid ..).hom ≫ₐ t.aux ◁ₐ
        ((congrArg (M.R i).v h).rec (aid _) :
           Mor (M.V i A) ((M.R i).v t.g)))).push
        ((a i).wr (P.cut i A) t.aux) := by
  have e : A = word t := by rw [word, ← h, undeg_deg]
  subst A
  rw [Plate.atom, penny_signed, Machine.orient, dite_eq_left h]

private lemma penny_atom (A : Tokens) (Y : M.N i) :
    P.atom i ⟨deg A, Y⟩ (Slip.penny M i (undeg (deg A))) =
      ((a i).eval.map (tBraid _ _).hom).push ((a i).wr (P.cut i A) Y) := by
  refine (penny_aux P i _ A rfl).trans ?_
  change ((a i).eval.map ((tBraid (M.V i A) Y).hom ≫ₐ Y ◁ₐ aid _)).push _ = _
  simp

private lemma penny_packet (A : Tokens) (Y : M.N i) :
    P.packet i (.atom (deg A) Y) (fun _ => Slip.penny M i (undeg (deg A))) =
      ((a i).eval.map ((tBraid ..).hom ≫ₐ M.into i (.atom (deg A) Y) ())).push
        ((a i).wr (P.cut i A) Y) := by
  let : Unique (Pkt.atom (deg A) Y).idx := inferInstanceAs (Unique Unit)
  rw [Plate.packet, show Finset.univ = ({()} : Finset (Pkt.atom (deg A) Y).idx)
      from Finset.univ_unique, Finset.sup_singleton]
  erw [penny_atom]
  erw [AF.map_seq, Mor.seq_push]
  rfl

end

open ArithmeticIntersections Arith Emission Solo Pair.Illum
open Solo.Stay.Stamp

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] {W : Palace S}
  [Reamp.{0}] [Serre.Available.{0}] {I : Type} {U : UFrame I}
  (H : Plaza.Station W U) {F : Face}
  (x : Pearl H.star U H.recd F)

open Filter

local notation "𝓡" => radio H.P H.recd x.toBuoy
local notation "𝓐" => H.star.lamp H.recd
local notation "penny" => EyeYear.penny _ x.slate.box

private lemma penny_valid : Receipts.Valid U penny := by
  have h : ∀ᶠ i in U.f, (x.bag i).Plain := x.valid.focal.plain
  filter_upwards [h] with i plain j
  apply Slip.penny_valid
  change (undeg (deg (x.bag i))).Plain
  rw [undeg_deg]
  exact plain

private lemma penny_payment (P : Plate 𝓐) (i : I) :
    P.claim penny i = (𝓡 i).shot.toss (P.cut i (x.bag i)) := by
  have h := penny_packet P i (x.bag i) (𝓡 i).shot.aux
  let z := (𝓡 i).shot
  erw [(𝓐 i).wr_eq_fitted (z.x.socket z.v).fit (z.x.a.rich z.v)] at h
  exact h

theorem token_vote {t : XP.Narrow (H.star.years I)} {q y : ℚ}
    (g : Oriel.Assay t U F q H.recd y)
    (l : XP.Live F q x.fare y) :
    g.token x.slate.box =
      ((𝓡).table U).vote (fun i => (𝓡 i).shot.toss
        (((t.duo F q H.recd).hi y).cut i (x.bag i))) := by
  have s := x.wave.swarm le_rfl
  have ok : ((𝓡).table U).Ok := g.ok s
  apply (Oriel.Assay.plate (g.ok s)).hom_monic.push_injective
  erw [EyeYear.token_quote g l s (penny_valid H x),
      Stereo.Table.push ((𝓡).table U) ok]
  exact congrArg _ (funext (penny_payment H x ((t.duo F q H.recd).hi y)))

end OAI.NumberTheory.Langlands.LatticeModifications.WVertex
