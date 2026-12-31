module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TieLoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bean.Spindle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Till.Capacity
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RigBunker
public import OAI.NumberTheory.Langlands.WallPolicy

/-!
# Ordnance as a till

Paper 4. For saturation, fix an ordnance and choose an anchor
containing all necessary measurements. Refine the anchor while
working with prices on the anchor's touches. The system trades only
prices determined by fees, so transplant uniqueness suffices for
compatibility.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

open AG Filter

variable {R : Roster} {S : Shape R}
variable {A : Ordnance S}

namespace Rig

/-- Touches on a rig. -/
abbrev Fingers (X : A.Rig) := X.farm.param.Touch

abbrev Notes (X : A.Rig) := VDivR X.farm.param
abbrev Chord (X : A.Rig) := EPicR X.farm.special.gd

variable {X Y Z : A.Rig}

def prompt (Y : A.Rig) {X : A.Rig} (h : X ≤ Y) : X.Arrow Y := Classical.choice h

def Arrow.drop (a : X.Arrow Y) : Y.Fingers → X.Fingers := a.farmMap.drop a.unit

def Arrow.chime (a : X.Arrow Y) : X.Chord →ₗ[ℝ] Y.Chord :=
  EPicR.pull a.transplant.map

variable (X)

abbrev till (u : ℝ) : Till S X.Fingers where
  money := u
  Stage := X.Above
  filter := atTop
  O i := i.val.O
  farm i := i.val.farm
  look i := (i.val.prompt i.property).drop
  traded :=
    { carrier := {f | ∀ x y : X.Fingers, x.eval = y.eval → f x = f y}
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun a b x y h => congrArg₂ (· + ·) (a x y h) (b x y h)
      smul_mem' := fun q _ a x y h => congrArg (q • ·) (a x y h) }

/-- Horizon pulled along this till, independent of the money. -/
def hangs : X.Chord →ₗ[ℝ] (i : X.Above) → i.val.Chord :=
  LinearMap.pi fun i => (i.val.prompt i.property).chime

def note (u : ℝ) : X.Notes →ₗ[ℝ] (X.Fingers → ℝ) :=
  u⁻¹ • LinearMap.pi fun x => x.eval

lemma note_apply (u d x) : X.note u d x = x.eval d / u := by
  rw [div_eq_inv_mul]; rfl

variable {X} {u : ℝ}

lemma hangs_apply (L : X.Chord) (i) :
    X.hangs L i = (i.val.prompt i.property).chime L := rfl

lemma till_money : (X.till u).money = u := rfl

lemma till_look (i : X.Above) : (X.till u).look i = (i.val.prompt i.property).drop := rfl

lemma Arrow.eval_drop (a : X.Arrow Y) (y d) :
    y.eval (a.transplant.fee d) = (a.drop y).eval d :=
  VDivR.eval_pull y.A y.hx a.farmMap.gdMap a.farmMap.away d

lemma Arrow.chime_trans (a : X.Arrow Y) (b : Y.Arrow Z) (L : X.Chord) :
    (a.trans b).chime L = b.chime (a.chime L) := by
  rw [chime,transplant_trans]
  exact EPicR.pull_comp _ _ _

lemma Arrow.weak (a : X.Arrow Y) {L} (h : L ∈ X.farm.special.gd.weak) :
    a.chime L ∈ Y.farm.special.gd.weak :=
  GD.weak_pull _ h

lemma hangs_weak {L} (h : L ∈ X.farm.special.gd.weak) :
    (X.till u).Weak (X.hangs L) :=
  .of_forall fun i => (i.val.prompt i.property).weak h

lemma feet (hu : 0 < u) (d : X.Notes) (i : X.Above) :
    (X.till u).Fits i (X.note u d) ((i.val.prompt i.property).transplant.fee d) := by
  intro z
  rw [note_apply,till_look,till_money,Arrow.eval_drop]
  exact (mul_div_cancel₀ _ hu.ne').symm

end Rig

/-- The ordnance gives all the till operations over any anchoring rig. -/
structure Klavier (A : Ordnance S) : Prop extends A.bunker.Policy where
  good (X : A.Rig) {u} (hu : 0 < u) (cash : Till.Cash u) : (X.till u).Good
  fine (X : A.Rig) {u} (i) : (X.till u).Fine i

namespace Klavier

variable {X Y : A.Rig} {u : ℝ}
variable (k : A.Klavier)
include k

set_option backward.isDefEq.respectTransparency.types false in
lemma directed : IsDirectedOrder A.Rig :=
  ⟨fun X Y => by simpa using! k.upper X Y⟩

lemma many : (X.till u).filter.NeBot := by
  let : Nonempty X.Above := ⟨⟨X,le_rfl⟩⟩
  have : IsDirectedOrder X.Above := ⟨fun x y => by
    have := k.directed
    obtain ⟨z,h,j⟩ := exists_ge_ge x.val y.val
    exact ⟨⟨z,x.property.trans h⟩,h,j⟩⟩
  exact inferInstanceAs (atTop : Filter X.Above).NeBot

lemma transpose (a b : X.Arrow Y) : a.transplant = b.transplant :=
  k.uniq a.move b.move

lemma chime (a b : X.Arrow Y) : a.chime = b.chime := by
  unfold Rig.Arrow.chime
  rw [k.transpose a b]

lemma ok (a : X.Arrow Y) : a.transplant.OK := (k.transfer a.move).toOK

lemma fee_note (hu : 0 < u) (d : X.Notes) (i : X.Above) :
    (X.till u).fee i (X.note u d) =
      (i.val.prompt i.property).transplant.fee d :=
  (Rig.feet hu d i).fee_eq (k.fine X i)

lemma fc_note (hu : 0 < u) (d : X.Notes) (i : X.Above) :
    (X.till u).fc i (X.note u d) = X.hangs (X.farm.cl d) i := by
  rw [Till.fc_def,k.fee_note hu]
  exact (k.ok _).cl d

lemma paid (hu : 0 < u) {d : X.Notes} (r : RealCoeff.Rational d) :
    (X.till u).Paid (X.note u d) := by
  refine ⟨fun x y h => ?_,.of_forall fun i => ⟨_, (k.ok _).rational r,Rig.feet hu d i⟩⟩
  rw [Rig.note_apply,Rig.note_apply,h]

lemma line_note (hu : 0 < u) (L : X.Chord) (d : X.Notes) :
    (X.till u).line (X.hangs L) (X.note u d) = X.hangs (L - X.farm.cl d) := by
  rw [map_sub]
  funext i
  rw [Till.line,k.fc_note hu]; rfl

lemma gold (hu : 0 < u) {d : X.Notes} {L} (r : RealCoeff.Rational d)
    (w : L - X.farm.cl d ∈ X.farm.special.gd.weak) :
    (X.till u).Gold (X.hangs L) (X.note u d) := by
  refine Till.gold_of (k.paid hu r) ?_
  change (X.till u).Weak ((X.till u).line _ _)
  rw [k.line_note hu]
  exact Rig.hangs_weak w

end Klavier
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
