module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.TapeFlip
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.RelayRect
public import OAI.CategoryTheory.Langlands.SwapRight
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-! Three-wire rotation and splittings. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape

open CategoryTheory.Langlands
open Slot
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal
open ArithmeticIntersections Arith Filter
open scoped Ac _root_.Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}
    {r : ℝ} {t : Tape B.P r} {l : t.Label L.K} (hl : L.IsTape l)
    {X Y : B.R.N} {w u : NNReal}
variable {q p : Nat.Primes} {f g : Profile L.K}

def twistJet (w : NNReal) (f : Profile L.K) (x : L.unary.pred (X ⊗ₒ Y)) :
    L.unary.pred ((X ⊗ₒ hl.wire w) ⊗ₒ Y) :=
  L.unary.map (tSwapRight _ _ _).hom (hl.jet w f x)

variable [WindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

variable (hf : f.mass ≤ w)
include hf

lemma jet_spectator (x : L.unary.pred X) (Y) :
    L.unary.map (tAssoc Y _ _).hom (hl.jet w f (L.unary.ten.lcyl Y x)) =
      L.unary.ten.lcyl Y (hl.jet w f x) :=
  (hl.holds_page f).lcyl hf Y x

lemma twist_cyl (x : L.unary.pred X) (Y) :
    hl.twistJet w f (L.unary.ten.cyl Y x) = L.unary.ten.cyl Y (hl.jet w f x) := by
  rw [twistJet, tSwapRight_hom, L.unary.map_seq, ← hl.jet_iso hf, L.unary.map_seq]
  change L.unary.map _ (L.unary.map _ (hl.jet _ _ (L.unary.ten.lcyl _ _))) = _
  rw [hl.jet_spectator hf, L.unary.ten.braid_lcyl]

lemma twist_lcyl (X) (y : L.unary.pred Y) :
    hl.twistJet w f (L.unary.ten.lcyl X y) =
      L.unary.pre (tAssoc X _ _).hom (L.unary.ten.lcyl X (hl.backside w f y)) := by
  rw [← L.unary.map_inv, ← L.unary.map_hom_eq_iff, twistJet, ← L.unary.map_seq,
    tSwapRight_assoc, L.unary.map_seq, hl.jet_spectator hf, backside, L.unary.ten.lcyl_map]

variable {Z : B.R.N}

lemma twist_pre (β : Mor Y Z) (y : L.unary.pred (X ⊗ₒ Z)) :
    hl.twistJet w f (L.unary.pre (X ◁ₐ β) y) =
      L.unary.pre ((X ⊗ₒ hl.wire w) ◁ₐ β) (hl.twistJet w f y) := by
  rw [twistJet, hl.jet_pre hf]
  exact L.unary.map_hom_pre _ _ (by rw [tSwapRight_nat, tMap_aid]) _

lemma twist_strip {β : Mor Y Z} {z : L.unary.pred Z}
    (hs : Split L.unary.toRawPP β z) (x : L.unary.pred X) :
    L.unary.pre ((X ⊗ₒ hl.wire w) ◁ₐ β)
        (L.unary.pre (tAssoc X _ _).hom (L.unary.ten.lcyl X (hl.backside w f z)) ⊔
          L.unary.ten.cyl Z (hl.jet w f x)) =
      L.unary.ten.cyl Y (hl.jet w f x) := by
  have h := congrArg (hl.twistJet w f) (hs.strip x)
  rw [hl.twist_pre hf] at h
  rw [← hl.twist_lcyl hf, ← hl.twist_cyl hf, ← hl.twist_cyl hf, ← h]
  simp only [twistJet, hl.jet_sup hf, L.unary.map_sup]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape
