module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice.Harbor.Short
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice.Swap

/-!
# The short entropy bound

On the decoupled short canvas, cooling fine noise affects only the
left factor; catalyst and the entropy test involve only the right.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice

open EN

open Canvas Budget

variable {ι B : Type} [Fintype ι] {d : Budget} {F C : Lab finiteKit}

variable [AddCommGroup B]
  {H : Geo finiteKit} {D : ALab finiteKit} {w T : ℝ}
  {s : Job ι B d F C}

namespace Harbor
open FinLaw
variable {p : Pair s} {g : Game s H D w T} (h : Harbor g p)

private abbrev Left := ((nn p).prod p.Bix).prod (s.P.prod (h.Bix.prod h.Z))
private abbrev Right := h.New.prod h.Z

private def frame (i : p.Room) : h.Left.prod h.Right :=
  (((seed p i, block p i), p.pad i, h.t i, h.z' i), h.post i, h.r i)

private def readA : Piece h.Right (h.mid.a.C.lab.prod h.Z) :=
  (catPiece ..).prod (.all _)
private def readW : Piece h.Right C :=
  (Piece.snd ..).comp (.fst ..)
private def readN : Piece h.Left ((nn p).prod p.Bix) := {
  rest := s.P.prod (h.Bix.prod h.Z)
  coord := {
    toEquiv := {
      toFun v := (v.1, v.2.1, v.2.2.1, (h.slip v.1.1).symm v.2.2.2)
      invFun v := (v.1, v.2.1, v.2.2.1, h.slip v.1.1 v.2.2.2)
      left_inv := by intro v; simp
      right_inv := by intro v; simp
    }
    isMap' := trivial
  }
}

private lemma aeq (i j : p.Room) :
    p.cat i = p.cat j ↔ h.a i = h.a j ∧ h.r i = h.r j := by
  rw [← h.route.symm.injective.eq_iff]
  exact Prod.ext_iff

private lemma fiberA (i j : p.Room) :
    p.aPiece i = p.aPiece j ↔ h.readA (h.frame i).2 = h.readA (h.frame j).2 :=
  h.route.symm.injective.eq_iff.symm

private lemma xyz_eq {i j : p.Room} (r : h.r i = h.r j) (w : p.wRead i = p.wRead j) :
    p.ell i = p.ell j ↔ h.k i = h.k j ∧ h.t i = h.t j ∧ h.z i = h.z j := by
  have k : p.ell i = p.ell j ↔ h.xyz i = h.xyz j := by
    unfold xyz lo
    rw [r, (h.row ..).symm.injective.eq_iff, w, add_left_inj]
    exact p.bridge.injective.eq_iff.symm
  rw [k]
  exact Prod.ext_iff.trans (and_congr Iff.rfl Prod.ext_iff)

private lemma fiberN (i j : p.Room) :
    p.nPiece.compl i = p.nPiece.compl j ↔
    (h.readN.comp (.fst ..)).compl (h.frame i) =
    (h.readN.comp (.fst ..)).compl (h.frame j) := by
  have key (i) :
      (h.readN.comp (.fst ..)).compl (h.frame i) =
      ((p.pad i, h.t i, h.z i), ((h.a i, h.k i), p.wRead i), h.r i) := by
    exact Prod.ext (Prod.ext rfl (Prod.ext rfl ((h.slip _).symm_apply_apply _))) rfl
  rw [Pair.Fit.n_compl, h.aeq, key, key]
  constructor
  · rintro ⟨⟨a, r⟩, w, p, l⟩
    obtain ⟨k, t, z⟩ := (h.xyz_eq r w).mp l
    rw [a, r, w, p, k, t, z]
  · intro e
    repeat erw [Prod.mk.injEq] at e
    obtain ⟨⟨p, t, z⟩, ⟨⟨a, k⟩, w⟩, r⟩ := e

    exact ⟨⟨a, r⟩, w, p, (h.xyz_eq r w).mpr ⟨k, t, z⟩⟩

private lemma loaded [ReadingComparisonResults] :
    ∃ (x : State H h.Left) (y : State H h.Right),
      Close (shipmentFee d * T * √w) (tile id (p.X g)) (tile h.frame (x ⊗ₑ y)) := by
  refine ⟨(p.lb.thermal H T ⊗ₑ anchor H _ T) ⊗ₑ
    (0 ⊗ₑ (anchor H _ T ⊗ₑ anchor H _ T)), h.base ⊗ₑ 0, ?_⟩
  convert h.shipment using 1
  exact (show ∀ B A P R Z T S : Canvas H p.Room,
      (S * B * (P * (T * Z))) * (A * R) = A * R * (T * Z) * S * B * P by intros; ac_rfl)
    (blockTile (T := T)) h.baseTile (tile p.pad (0 : State H s.P))
    (tile h.r (0 : State H h.Z)) (tile h.z' (anchor H _ T))
    (tile h.t (anchor H _ T)) (seedTile (T := T))

def dockToll (d : Budget) := 2 * (d.L * shipmentFee d)

lemma tiny_toll : Tiny dockToll := (tiny_ship.mul_left tame_L).const_mul 2

include h in
lemma toll [ReadingComparisonResults] :
    p.drop g ≤ dockToll d * T * w := by
  obtain ⟨x, y, hx⟩ := h.loaded
  have f := fire hx p.aPiece (h.readA.comp (.snd ..)) h.fiberA T
  rw [heat_comp_snd] at f
  have b := ice f p.nPiece (h.readN.comp (.fst ..)) h.fiberN g.time
  rw [cool_comp_fst g.time] at b
  have scale := Pair.Fit.smoke_budget g (tiny_ship.nonneg d)
  have sf := (smoke f p.wPiece (h.readW.comp (.snd ..))
    (fun _ _ => Iff.rfl)).trans scale
  have sb := (smoke b p.wPiece (h.readW.comp (.snd ..))
    (fun _ _ => Iff.rfl)).trans scale
  rw [entropy_comp_snd, abs_le] at sf sb
  unfold Pair.drop Pair.splitFine Pair.splitStart dockToll
  linarith only [sf.2, sb.1]

end Harbor

def baseFee (d : Budget) := Harbor.dockToll d + Pair.Fit.priceFee d

lemma tiny_base : Tiny baseFee := Harbor.tiny_toll.add Pair.Fit.tiny_price

lemma Game.pay_short [ReadingComparisonResults] [RealAPI] [RayAPI] [ReadAPI] [Subsingleton B]
    (g : Game s H D w T) (m : Match s) (ht : 0 < T) (small : d.L * d.δ ≤ 1 / 8)
    (wide : Wide g.J.J s.c.σ 1) :
    g.price m ≤ baseFee d * T * w := by
  obtain ⟨p, ⟨h⟩⟩ := Harbor.available g ht wide small
  unfold baseFee
  linarith only [(abs_le.mp (h.fit.price m)).2, h.toll]

end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Twice
