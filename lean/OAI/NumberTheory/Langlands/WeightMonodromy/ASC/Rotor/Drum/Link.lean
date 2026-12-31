module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Drum
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Draft
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Send
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.Weave
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Paying
import OAI.NumberTheory.Langlands.ScorePieceRead
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.LayerPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.WeaveRank
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-! The winding knots on a drum. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open Winding

namespace Drum

variable {R : Arith} [R.Coherent] {K : GField}
  (d : Drum R K) (Y : R.Bundle)

/-- The list of pieces and their join for age scores on a passive marker. -/
def parts (u : K.G → Score2 Y.Cut) : K.G → (d.bundle.tensor Y).Cut :=
  scorePieces d.bundle Y d.slot d.I (fun g => (u g).toScore)

def knot (u : K.G → Score2 Y.Cut) : (d.bundle.tensor Y).Cut :=
  ⨆ g, d.parts Y u g

theorem parts_run (m : Motion d.w) (x : K.G → Score2 Y.Cut) :
    d.parts Y (fun g => m.run (x g)) =
      pieces d.bundle Y d.slot d.I (fun _ => m.age) x := by
  funext g
  exact (piece_eq_scorePiece d.slots d.I g m.mono (x g)).symm

theorem parts_sup (x y : K.G → Score2 Y.Cut) :
    d.parts Y (x ⊔ y) = d.parts Y x ⊔ d.parts Y y :=
  funext fun _ => scorePiece_sup d.bundle Y d.slot d.I _ _ _

theorem parts_inf (x y : K.G → Score2 Y.Cut) :
    d.parts Y (x ⊓ y) = d.parts Y x ⊓ d.parts Y y :=
  funext fun _ => scorePiece_inf d.slots d.I _ _ _

theorem parts_zero : d.parts Y 0 = ⊥ :=
  funext fun g => scorePiece_bot d.slots d.I g le_rfl

theorem knot_sup (x y : K.G → Score2 Y.Cut) :
    d.knot Y (x ⊔ y) = d.knot Y x ⊔ d.knot Y y := by
  simp_rw [knot, parts_sup, Pi.sup_apply, iSup_sup_eq]

theorem knot_zero : d.knot Y 0 = ⊥ := by
  simp [knot, parts_zero]

variable {d Y} {x y : K.G → Score2 Y.Cut}

theorem direct (hx : ∀ g, x g ∈ Ages Y.Cut d.w) :
    iSupIndep (d.parts Y x) :=
  indep_scorePieces d.slots d.fits fun g => (hx g).2

theorem knot_inf (hx : ∀ g, x g ∈ Ages Y.Cut d.w)
    (hy : ∀ g, y g ∈ Ages Y.Cut d.w) :
    d.knot Y (x ⊓ y) = d.knot Y x ⊓ d.knot Y y :=
  scorePieces_inf d.slots d.fits (fun g => (hx g).2) (fun g => (hy g).2)

theorem knot_draft (hx : ∀ g, x g ∈ Ages Y.Cut d.w) (F : Score2 Y.Cut) :
    -(Score.ind (d.knot Y x)).pair ((Sb.pair d.bundle.gen Y.gen).rightHom.mapScore F.toScore) ≤
      draft d.I.len x F := by
  apply neg_le_neg
  refine sum_pair_le_coil _ (direct hx) _ (fun g => (x g).l2) _ _ ?_ _ F.l2
  intro g u
  rw [← one_mul (d.I.len / Nat.card K.G)]
  exact rk_scorePiece_inf d.slots (d.stamp_fits g) (hx g) u

end Drum

theorem Drum.knot_run {R : Arith} [Ambient R] {K : GField}
    (d : Drum R K) (Y : R.Bundle) (m : Motion d.w) (x : K.G → Score2 Y.Cut) :
    d.knot Y (fun g => m.run (x g)) =
      d.bay.coil Y (fun g => (x g).ge) m.age := by
  rw [Drum.knot, Drum.parts_run]
  rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

/-! Knots with marker-mounted ages; passage through a port. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open Winding

namespace Drum

variable {R : Arith} [Ambient R] {K : GField} {S : Static} {M : Mount S R}
  (d : Drum R K) (h : M.Valid) {A B : Alphabet}

abbrev shell (d : Drum R K) (M : Mount S R) (A : Alphabet) : R.Bundle :=
  d.bundle.tensor (M.r.tile A)

/-- The list of pieces and their join on mounted static tags. -/
def strands (x : K.G → S.Flag A) : K.G → (d.shell M A).Cut :=
  d.parts (M.r.tile A) (fun g => send h (x g))

def link (x : K.G → S.Flag A) : (d.shell M A).Cut :=
  d.knot (M.r.tile A) (fun g => send h (x g))

theorem eq_iSup (x : K.G → S.Flag A) :
    d.link h x = ⨆ g, d.strands h x g := rfl

theorem strands_run (m : Motion d.w) (x : K.G → S.Flag A) :
    d.strands h (fun g => m.run (x g)) =
      pieces d.bundle (M.r.tile A) d.slot d.I (fun _ => m.age) (fun g => send h (x g)) := by
  simp_rw [strands, send_run, parts_run]

theorem link_run (m : Motion d.w) (x : K.G → S.Flag A) :
    d.link h (fun g => m.run (x g)) =
      d.bay.coil (M.r.tile A) (fun g t => M.trait ((x g).ge t)) m.age := by
  simp_rw [link, send_run]
  exact d.knot_run _ m _

theorem strands_sup (x y : K.G → S.Flag A) :
    d.strands h (x ⊔ y) = d.strands h x ⊔ d.strands h y := by
  simp_rw [strands, Pi.sup_apply, send_sup]
  exact d.parts_sup _ _ _

theorem strands_inf (x y : K.G → S.Flag A) :
    d.strands h (x ⊓ y) = d.strands h x ⊓ d.strands h y := by
  simp_rw [strands, Pi.inf_apply, send_inf]
  exact d.parts_inf _ _ _

theorem strands_zero : d.strands h (A := A) 0 = ⊥ := by
  simp_rw [strands, Pi.zero_apply, send_zero]
  exact d.parts_zero _

theorem link_sup (x y : K.G → S.Flag A) :
    d.link h (x ⊔ y) = d.link h x ⊔ d.link h y := by
  simp_rw [link, Pi.sup_apply, send_sup]
  exact d.knot_sup _ _ _

theorem link_zero : d.link h (A := A) 0 = ⊥ := by simp [eq_iSup, strands_zero]

theorem strands_port (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x : K.G → S.Flag A) (g : K.G) :
    d.strands h (fun g => S.run p (x g)) g =
      M.r.weave d.bundle p (d.strands h x g) := by
  change _ = M.r.weaveHom d.bundle p _
  unfold strands parts scorePieces scorePiece IndepPair.wound
  simp only [ge_send, Rack.ge_run, h.push, Sb.rect_eq_tensor, RankHom.map_iSup]
  exact iSup_congr fun t => (M.r.weave_tensor d.bundle p _ _).symm

theorem link_port (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x : K.G → S.Flag A) :
    d.link h (fun g => S.run p (x g)) = M.r.weave d.bundle p (d.link h x) := by
  change _ = M.r.weaveHom d.bundle p _
  simp [eq_iSup, strands_port, RankHom.map_iSup]

/-- Ages within width. -/
abbrev Fits (x : K.G → S.Flag A) : Prop :=
  ∀ g, x g ∈ Ages (S.Cut A) d.w

variable {d} {x y : K.G → S.Flag A}

theorem Fits.send (hx : d.Fits x) :
    ∀ g, Rotor.send h (x g) ∈ Ages (M.r.tile A).Cut d.w := fun g => send_age h (hx g)

theorem Fits.direct (hx : d.Fits x) : iSupIndep (d.strands h x) :=
  Drum.direct (hx.send h)

theorem link_inf (hx : d.Fits x) (hy : d.Fits y) :
    d.link h (x ⊓ y) = d.link h x ⊓ d.link h y := by
  simp_rw [link, Pi.inf_apply, send_inf]
  exact knot_inf (hx.send h) (hy.send h)

theorem link_draft (hx : d.Fits x) (F : S.Flag A) :
    -(Score.ind (d.link h x)).pair
      ((Sb.pair d.bundle.gen (M.r.tile A).gen).rightHom.mapScore (send h F).toScore) ≤
      draft d.I.len x F := by
  refine (knot_draft (hx.send h) _).trans_eq ?_
  simp_rw [draft, pair_send]

end Drum
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

/-! Link loss plus charge. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open Winding

namespace Drum

/-- Passive tuple charge and arithmetic knot fee. -/
abbrev Attrition (R : Arith) (K : GField) :=
  (Y : R.Bundle) → (K.G → Y.Cut) → ℝ

variable {R : Arith} [Ambient R] {K : GField} {S : Static} {M : Mount S R}
  (d : Drum R K) (h : M.Valid) {A : Alphabet} (L : Attrition R K)

def leak (x : K.G → S.Flag A) : ℝ := L (d.shell M A) (d.strands h x)

def cash (J : (d.shell M A).Cut → ℝ) (x : K.G → S.Flag A) : ℝ :=
  d.leak h L x + J (d.link h x)

/-- Thermal scalar loss on our band. -/
def Scalar (c : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 d.w, L d.bundle (same d.bundle d.slot d.I fun _ => t) = c * t^2

end Drum
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
