module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Usher
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalSeatedAPI
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Denomination
import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Trip
import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Row
import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Play
import OAI.NumberTheory.Langlands.ED.IsScore.ScoreOps
import OAI.NumberTheory.Langlands.ED.Horizontal

/-! # The coach procession -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

namespace Depot
open Filter Topology
variable {I : Type} {U : UFrame I}
variable {k : Kit l m}
variable {T : Arith} {Q : PrimePlaces T} {a : Passage U (fun _ => R) T}
variable {t' : Tape Q L} {l' : t'.Label G} {m' : PrimeMotion Q G} {F : Map R T}
open ED
variable [Division]
variable {s : Scalar R} {s' : Scalar T} {r : ScalarBallot a F l m s l' m' s'}
variable {d : Type} [Fintype d]
variable {X : I → RelDiagram d m.H}
variable {p : Depot a k}

structure Cortege (p : Depot a k) (r : ScalarBallot a F l m s l' m' s')
    (X : I → RelDiagram d m.H) where
  A : Diagram d T.B
  land : Landing a (fun i => (X i).post (p.ground i)) A
  x (W) : p.Ticket r.toBallot (A := fun i => X i W) (land.bridge W)
  degree (W) : bdeg (A W) = (x W).flag.shift
  zero : (x 0).flag.shift = 0

namespace Cortege

variable (c : p.Cortege r X)
variable {W V : Width d}

def lift (f : Division.Arrow W V) : Lift (c.x W).coach (c.x V).coach :=
  ⟨c.A.map f,fun i => (X i).rel f,c.land.lifts f⟩

variable [RelAPI]
variable [SetupPricesAPI]

def parade : Parade Q L G d where
  obj W := (c.x W).flag
  map f := (c.x _).route (c.x _) (c.lift f)

open scoped ComplexOrder
lemma score [PencilExtension.{0}] (horizontal : s'.Horizontal c.A) : IsScore c.parade.shift := by
  let := r.ambient
  have h := horizontal.family r.right_valid
  have z := (c.degree 0).trans c.zero
  constructor
  · refine ⟨h.isDegree.poly.diff 0,fun W => ?_⟩
    have u := h.degree_affine W.mat
    rw [z,Complex.ofReal_zero,zero_add,h.isDegree.eval (Set.mem_univ _),c.degree] at u
    exact u.symm
  · intro x
    have u := h.degree_mono 0 x
    rw [zero_add,h.isDegree.eval (Set.mem_univ _),h.isDegree.eval (Set.mem_univ _),
      z,c.degree] at u
    exact u.1

variable {D : Set (Width d)}

private def trip (h : IsPencil s'.target D c.A) {W} (hw : W ∈ D) (i : d) :
    Trip (c.x W) (c.x (W + axis i)) (c.x (W + axis i + axis i)) where
  start := (c.lift (Division.s W i)).col (c.lift (Division.t W i))
  finish := (c.lift (Division.t _ i)).negate.row (c.lift (Division.s _ i))
  short := by
    rw [Lift.col_core, Lift.row_core, Lift.negate_core]
    exact h.pencil W hw i
  delta := by
    let := r.ambient
    simp only [← c.degree]
    exact (T.deg_exact (h.pencil W hw i)).symm.trans (deg_bip ..)

private lemma plays (w) (f : Division.Arrow W V) :
    (c.lift f).Plays ((c.x W).onTape w) ((c.x V).onTape w) ((c.parade.T w).map f) :=
  (c.x W).plays (c.x V) (c.lift f) w

lemma tape {w} (h : IsPencil s'.target D c.A) (ok : D ⊆ c.parade.domain w) :
    IsPencil s'.target D (c.parade.T w) where
  domain := h.domain
  id W hw := by
    refine Lift.Plays.same (c.plays w _) (Lift.plays_identity _) ?_ ((c.x W).lit w)
    rw [Lift.identity_core]
    exact h.id W hw
  comp _ _ _ u v j f g :=
    Lift.Plays.same (c.plays w _) (Lift.Plays.seq (c.plays w f) (c.plays w g))
      (h.comp u v j f g) ((c.x _).lit w)
  add _ _ u v f g :=
    Lift.Plays.same (c.plays w _) (Lift.Plays.add (c.plays w f) (c.plays w g))
      (h.add u v f g) ((c.x _).lit w)
  scalar W hw z := by
    refine Lift.Plays.same (c.plays w _) (scalar_plays r _ z _) ?_ ((c.x W).lit w)
    rw [scalar_core]
    exact h.scalar W hw z
  pencil W hw i := by
    have d := h.domain
    exact (c.trip h hw i).tape (ok hw) (ok (d.axis (d.axis hw i) i))
      (Lift.Plays.col (c.plays w _) (c.plays w _))
      (Lift.Plays.row (Lift.Plays.negate (c.plays w _)) (c.plays w _))

variable [EvalMPAPI]
variable [RatesAPI]

lemma slot (h : IsPencil s'.target D c.A) (w) {g} (hg : l.SlotOK 0 g) :
    IsPencil s'.target D (c.parade.slot w g) where
  domain := h.domain
  id W hw := by
    refine ((c.lift _).same _ ?_ w hg).trans (Lift.slot_identity _ w hg)
    rw [Lift.identity_core]
    exact h.id W hw
  comp _ _ _ u v j f g :=
    ((c.lift (Division.comp f g)).same ((c.lift f).seq (c.lift g))
      (h.comp u v j f g) w hg).trans
      ((c.lift f).slot_seq (c.lift g) w hg)
  add _ _ u v f g :=
    ((c.lift (f + g)).same ((c.lift f).add (c.lift g))
      (h.add u v f g) w hg).trans
      ((c.lift f).slot_add (c.lift g) w hg)
  scalar W hw z := by
    refine ((c.lift _).same _ ?_ w hg).trans (scalar_slot r _ z w hg)
    rw [scalar_core]
    exact h.scalar W hw z
  pencil W hw i := by
    have he := (c.trip h hw i).slot w hg
    simp only [trip,Lift.slot_col _ _ _ hg,Lift.slot_row _ _ _ hg,Lift.slot_negate _ _ hg] at he
    exact he

lemma valid [PencilExtension.{0}] (h : s'.Horizontal c.A) : c.parade.Valid l' m' s' where
  obj W := (c.x W).valid
  map f := (c.x _).route_valid (c.x _) (c.lift f)
  score := c.score h
  tape hw := c.tape (h.pencil.mono ((c.score h).upper hw).domain (Set.subset_univ _)) (fun _ => id)
  slot w _ hg := c.slot h.pencil w (r.fair_rates.slotOK.symm ▸ hg)

def seated : Seated a m false l l' p.c X c.parade where
  seat W := (c.x W).seat
  lifts f := (c.x _).lifts (c.x _) (c.lift f)

end Cortege
end Depot
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
