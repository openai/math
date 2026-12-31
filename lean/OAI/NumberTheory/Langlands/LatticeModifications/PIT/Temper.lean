module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.FusingOffice
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Kiosk
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterGrain

/-!
# Clipping leases

The lease measures errors with a non-additive "short" gauge `ν`.
In constructing Coat readers one uses ordinary length. They agree
on depth-annihilated intervals. To compare error criteria, we work on
sheets where low cut already contains the image of some fixed power
of the depth scalar, in Fog. We can then **choose** year cuts containing
this exactly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter
open scoped Ac Topology

namespace Film

variable (p : Film) {X Y : p.C}

/-- Powers of the depth scalar. -/
def force (X : p.C) : ℕ → Mor X X
| 0 => aid _
| n+1 => p.depth X ≫ₐ force X n

lemma force_natural (f : Mor X Y) (n) :
    f ≫ₐ p.force Y n = p.force X n ≫ₐ f := by
  induction n with
  | zero => simp only [force, Mor.seq_aid, Mor.aid_seq]
  | succ n ih => rw [force, force, ← Mor.seq_assoc, p.natural, Mor.seq_assoc, ih, Mor.seq_assoc]

abbrev foot (X) (n) := (p.force X n).range

lemma void_defect (S T : Sb X) (n) (h : p.foot X n ≤ T) :
    p.force (S.defect T) n = 0 := by
  have e : p.force T.quot n = 0 := by
    rw [← T.proj_epic.cancel, p.force_natural, Mor.seq_zero, ← Mor.range_le_ker_iff, T.ker_proj]
    exact h
  rw [Sb.defect, ← (T.proj.push S).incl_monic.cancel, ← p.force_natural, e]
  simp

abbrev value (X : p.C) := p.factor * len p.C X

lemma value_nonneg (X) : 0 ≤ p.value X :=
  mul_nonneg p.pos.le ((len _).nonneg _)

lemma value_le (n : ℕ) (h : p.force X n = 0) :
    p.value X ≤ n * p.ν X := by
  induction n generalizing X with
  | zero =>
    rw [value, (len _).isZero h]
    simp
  | succ n ih =>
    have g : p.force (p.depth X).range.obj n = 0 := by
      rw [← (p.depth X).range.incl_monic.cancel, ← p.force_natural,
        Mor.zero_seq, ← Mor.le_ker_iff, Mor.range_le_ker_iff]
      exact h
    rw [value, ← (len p.C).sb_add_quot (p.depth X).range, mul_add,
      Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ((ih g).trans (mul_le_mul_of_nonneg_left
      (p.monic (p.depth X).range.incl_monic) (Nat.cast_nonneg _))) le_rfl

lemma ν_le_value (X : p.C) : p.ν X ≤ p.value X :=
  mul_le_mul_of_nonneg_left ((len _).epic_le (p.depth X).range.proj_epic) p.pos.le

end Film

variable {I : Type} (U : UFrame I) (p : I → Film)

/-- Total-length assembly, prior to measuring in Fog. -/
abbrev ridge : Coat.Air U (fun i => (p i).H) :=
  ⟨fun i => (p i).factor,fun i => (p i).pos.le⟩

def Footed {X : ∀ i, (p i).C} (T : ∀ i, Sb (X i)) : Prop :=
  ∃ n : ℕ, ∀ᶠ i in U.f, (p i).foot (X i) n ≤ T i

namespace ridge

variable [Serre.Available.{0}] {X : ∀ i, (p i).C}

abbrev sub (T : ∀ i, Sb (X i)) :=
  (ridge U p).plan.sub ((ridge U p).obj X) T

abbrev cut (T : ∀ i, Sb (X i)) :=
  (haze U p).fuse.cut T

lemma le_iff (S T : ∀ i, Sb (X i)) :
    sub U p S ≤ sub U p T ↔
      Tendsto (fun i => (p i).value ((S i).defect (T i))) U.f (𝓝 0) := by
  simp_rw [sub, Bulk.sub_le_iff, Sb.gap_eq_rk, Length.rk_incl_seq]
  rfl

variable {U p} {S T : ∀ i, Sb (X i)}

lemma reduce (h : sub U p S ≤ sub U p T) :
    cut U p S ≤ cut U p T :=
  (haze.cut_le ..).mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((le_iff ..).mp h) (fun i => (p i).nonneg _) (fun i => (p i).ν_le_value _))

lemma lift (t : Footed U p T) (h : cut U p S ≤ cut U p T) :
    sub U p S ≤ sub U p T := by
  obtain ⟨n,t⟩ := t
  have k := ((haze.cut_le ..).mp h).const_mul (n : ℝ)
  rw [mul_zero] at k
  exact (le_iff ..).mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds k
    (Eventually.of_forall fun i => (p i).value_nonneg _)
    (t.mono fun i ti => (p i).value_le n ((p i).void_defect _ _ n ti)))

lemma lift_eq (s : Footed U p S) (t : Footed U p T)
    (h : cut U p S = cut U p T) :
    sub U p S = sub U p T :=
  le_antisymm (lift t h.le) (lift s h.ge)

end ridge

variable [Serre.Available.{0}]

lemma ridge.elen {X : ∀ i, (p i).C}
    (k : ∀ i, (p i).Clear (X i)) :
    Langlands.elen _ ((ridge U p).obj X) = (haze U p).ν ((haze U p).fuse.obj X) := by
  refine tendsto_nhds_unique ((ridge U p).plan.tendsto_elen _)
    ((haze.tendsto U p X).congr ?_)
  intro i
  rw [(p i).cost_clear (k i), ENNReal.ofReal_mul (p i).pos.le]
  rfl

section Pin

omit [Serre.Available]

variable {p : Film} {X : p.C}

/-- An exactly short interval. -/
structure Pin (p : Film) (X : p.C) where
  top : Sb X
  bottom : Sb X
  incl : bottom ≤ top
  deep : (p.depth X).push top ≤ bottom

namespace Pin

variable (a : Pin p X)

abbrev port : Port p := ⟨X,a.top,a.bottom⟩

abbrev ball := a.port.gapObj

def clip : Sq X a.ball :=
  Sq.span _ _ a.top.incl_monic a.port.quotient_epic

lemma hi : a.clip.hi = a.top := by rw [clip, Sq.span_hi, Sb.range_incl]

lemma lo : a.clip.lo = a.bottom := by
  rw [clip, Sq.span_lo, Port.quotient_ker]
  change a.top.incl.push (a.top.incl.pull a.bottom) = _
  rw [Mor.push_pull, Sb.range_incl, inf_of_le_left a.incl]

lemma clear : p.Clear a.ball := by
  rw [Film.Clear, ← a.port.quotient_epic.cancel, p.natural, Mor.seq_zero,
    ← Mor.range_le_ker_iff, Port.quotient_ker, ← Mor.push_le_iff,
    ← Mor.range_seq, ← p.natural, Mor.range_seq, Sb.range_incl]
  exact a.deep


def cut : Bool → Sb X
| true => a.bottom
| false => a.top

end Pin

lemma Film.depth_le (S : Sb X) : (p.depth X).push S ≤ S := by
  have : (p.depth X).push S.incl.range ≤ S := by
    rw [← Mor.range_seq, p.natural, Mor.range_seq]
    exact (S.incl.push_mono le_top).trans (S.incl.push_top.trans S.range_incl).le
  rwa [Sb.range_incl] at this

def buckle (p : Film) (n : ℕ) {X : p.C} (S T : Sb X) : Pin p X where
  top := S ⊔ (T ⊔ p.foot X n)
  bottom := (p.depth X).push S ⊔ (T ⊔ p.foot X n)
  incl := sup_le_sup (Film.depth_le S) le_rfl
  deep := by rw [Mor.push_sup]; exact sup_le_sup le_rfl (Film.depth_le _)

lemma buckle_foot (S T : Sb X) n k :
    p.foot X n ≤ (buckle p n S T).cut k := by
  cases k <;> exact le_sup_of_le_right le_sup_right

lemma buckle_zero (S T : Sb X) k :
    (buckle p 0 S T).cut k = ⊤ :=
  top_unique ((show ⊤ ≤ p.foot X 0 from by simp [Film.foot,Film.force]).trans (buckle_foot ..))

end Pin


lemma pin_price {X : ∀ i, (p i).C} (a : ∀ i, Pin (p i) (X i)) :
    elen _ ((ridge U p).obj fun i => (a i).ball) =
      (haze U p).ν ((ridge.cut U p fun i => (a i).top).defect
        (ridge.cut U p fun i => (a i).bottom)) :=
  (ridge.elen U p fun i => (a i).clear).trans
    (Ports.ν_gapObj U fun i => (a i).port)

namespace Office

variable {D ι : Type} {M : Machine I} (o : Office M D) (s : Station I)
variable (x : Sheet M.N D)

/-- Amplitude bound `n`. -/
def Stops (n : ℕ) :=
  ridge.cut s.U o.ink (fun i => (o.ink i).foot (o.obj x.box i) n) ≤ o.airRoom s x true

structure Tight : Prop extends o.Rules s x where
  stops : ∃ n, o.Stops s x n

open Classical in
def pitch := if h : o.Tight s x then h.stops.choose else 0

variable {o s x} in
lemma Tight.pitch_ok (h : o.Tight s x) : o.Stops s x (o.pitch s x) := by
  rw [pitch, dite_eq_left h]
  exact h.stops.choose_spec

def pin (i : I) :=
  buckle (o.ink i) (o.pitch s x) (o.room x false i) (o.room x true i)

abbrev ridgeCut (k : Bool) :=
  ridge.sub s.U o.ink (fun i => (o.pin s x i).cut k)

lemma footed (k) : Footed s.U o.ink (fun i => (o.pin s x i).cut k) :=
  ⟨o.pitch s x, Eventually.of_forall fun _ => buckle_foot ..⟩

variable {o s x} in
lemma Tight.cut (h : o.Tight s x) (k) :
    ridge.cut s.U o.ink (fun i => (o.pin s x i).cut k) = o.airRoom s x k := by
  cases k
  · unfold ridge.cut pin Pin.cut buckle
    dsimp only
    rw [Fuse.cut_sup, Fuse.cut_sup]
    exact (congrArg (_ ⊔ ·) (sup_of_le_left h.pitch_ok)).trans
      (sup_of_le_left h.toRules.airRoom_le)
  · unfold ridge.cut pin Pin.cut buckle
    dsimp only
    rw [Fuse.cut_sup, Fuse.cut_sup]
    exact (congrArg (_ ⊔ ·) (sup_of_le_left h.pitch_ok)).trans
      (sup_of_le_right ((haze.cut_le ..).mpr h.deep))

lemma pin_tame :
    elen _ ((ridge s.U o.ink).obj fun i => (o.pin s x i).ball) ≠ ⊤ := by
  rw [pin_price]
  change (haze s.U o.ink).ν ((ridge.cut s.U o.ink fun i => (o.pin s x i).cut false).defect
    (ridge.cut s.U o.ink fun i => (o.pin s x i).cut true)) ≠ ⊤
  by_cases h : o.Tight s x
  · rw [h.cut, h.cut]
    exact h.toRules.good.finite
  · simp_rw [pin,pitch,dite_eq_right h,buckle_zero]
    refine Eq.trans_ne ?_ ENNReal.zero_ne_top
    exact (Fog.ν_eq_zero ..).mpr ((Fog.le_iff_defect ..).mp le_rfl)


abbrev land :=
  (ridge s.U o.ink).obj (o.obj x.box)

abbrev ball :=
  (ridge s.U o.ink).obj fun i => (o.pin s x i).ball

def ridgeSq : Sq (o.land s x) (o.ball s x) :=
  (ridge s.U o.ink).plan.sq _ _ fun i => (o.pin s x i).clip

lemma ridge_hi : (o.ridgeSq s x).hi = o.ridgeCut s x false := by
  rw [ridgeSq, ULPlan.sq_hi]
  simp_rw [Pin.hi]
  rfl

lemma ridge_lo : (o.ridgeSq s x).lo = o.ridgeCut s x true := by
  rw [ridgeSq, ULPlan.sq_lo]
  simp_rw [Pin.lo]
  rfl

def ridgeMap (y) (f : MX M x.box y.box) : Mor (o.land s x) (o.land s y) :=
  (ridge s.U o.ink).plan.map _ _ (o.map f)

@[instance_reducible]
def kiosk {p : Coat.Paper M.R} (d : p.Storage) :
    Coat.Kiosk D (fun i => (o.lamp i).eye) (ridge s.U o.ink) p where
  mask := o.mask
  store := d
  ball x i := (o.pin s x i).ball
  clip x i := (o.pin s x i).clip
  tame := o.pin_tame s

namespace Tight
variable {o s x} {y : Sheet M.N D} (hx : o.Tight s x) (hy : o.Tight s y)
include hx hy

lemma cliff (f : MX M x.box y.box) (z : Bool) (h : (o.lease s).pass z x y f) (k) :
    (o.ridgeMap s x y f).push (o.ridgeCut s x k) ≤ o.ridgeCut s y (k || z) := by
  rw [ridgeMap, ridgeCut, ridge.sub, ← ULPlan.sub_push]
  apply ridge.lift (o.footed ..)
  rw [hy.cut,ridge.cut,Fuse.cut_push]
  rw [← ridge.cut,hx.cut]
  exact (hx.toRules.pass_iff hy.toRules f z).mp h k

variable {p : Coat.Paper M.R} (d : p.Storage)

lemma pass (f : MX M x.box y.box) (z : Bool) (h : (o.lease s).pass z x y f)
    (k : p.guard.OK s.U f) :
    (o.kiosk s d).passage.pass z x y f := by
  cases z
  · have a : (o.ridgeSq s x).Carries (o.ridgeSq s y) (o.ridgeMap s x y f) := by
      constructor <;> (simp only [ridge_lo,ridge_hi]; first
        | exact hx.cliff hy f false h true
        | exact hx.cliff hy f false h false)
    have q : (o.kiosk s d).Sends x y f a.map := Coat.Kiosk.sends k a.square
    exact q.pass
  · have a : (o.ridgeSq s x).Square (o.ridgeSq s y) (o.ridgeMap s x y f) 0 := by
      intro _ b h'
      rw [Mor.zero_apply, ← Sq.mem_lo,ridge_lo]
      apply Mor.push_le_iff.mp (hx.cliff hy f true h false)
      rw [← ridge_hi]
      exact (Sq.mem_hi _).mpr ⟨_,h'⟩
    have q : (o.kiosk s d).Sends x y f 0 := Coat.Kiosk.sends k a
    exact ⟨⟨_,q⟩, fun _ => q.eq⟩

end Tight
end Office
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

