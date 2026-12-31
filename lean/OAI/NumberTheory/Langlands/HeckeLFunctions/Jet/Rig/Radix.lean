module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig.Fresh
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Radix
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Projection
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.KernelBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.RectangularProfile
import OAI.NumberTheory.Langlands.CutsFinite
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkOps

/-!
# Radix step on diagonal sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig

open scoped Ac
open FundamentalCurve CategoryTheory.Langlands.Prolongation

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {V : Ac.{0}} [Abel V] [Tensor V]
  {i : TFun H V} {t : CohomTape H} {c : Cohom i t}

variable (hc : c.Good Set.univ) {p q : Nat.Primes} (k : c.Koszul p q) {m : ℝ}

include hc k

lemma spin_down (X) (hm : 0 ≤ m) (h : ((c.rad0 p m (m+m)).app X).Monic) :
    ((c.rad0 p 0 m).app X).Monic := by
  have e := hc.rad0_comm (Set.mem_univ p) (Set.mem_univ q) hm hm (zero_add _) X
  intro a b f
  have g : (c.rad0 q 0 m).app X a = (c.rad0 q 0 m).app X b := by
    apply h
    rw [← Mor.seq_apply, ← Mor.seq_apply, ← e, Mor.seq_apply, Mor.seq_apply, f]
  apply (k.rad0 hm hm (zero_add _) X).2
  simp [bip.lift, f, g]

variable [LengthComplete H] {B : H} {X : V}

omit k in
lemma red_cut (r : Mor (i B) X) (hm : 0 < m) :
    (inc H).sub (c.cut hm r.ker) = ((hc.read hm B).hom ≫ₐ (c.H0 m).map r).ker := by
  rw [hc.cut_read, (hc.leftExact _).sub_ker, Mor.ker_seq]

/-- To show the smaller step is monic on X it suffices that X is covered
at width m by a horizontal, with the kernel cut satisfying radix saturation
from m to 2m. This is our version of det:jet's localization argument,
using the pencil via Koszul directly. -/
lemma spin (r : Mor (i B) X) (hm : 0 < m)
    (h : ((c.H0 m).map r).Epic)
    (sat : ((t.rad p hm (add_pos hm hm)) ▷ₐ B).pull (c.cut _ r.ker) =
      c.cut hm r.ker) :
    ((c.rad0 p 0 m).app X).Monic := by
  apply spin_down hc k _ hm.le
  have e := congrArg (inc H).sub sat
  rw [(inc_exact H).sub_pull, red_cut hc, red_cut hc,
    ← Mor.ker_seq, ← Mor.seq_assoc, hc.read_rad (Set.mem_univ p) hm (by linarith),
    Mor.seq_assoc, ← AT.natural, ← Mor.seq_assoc, Mor.ker_seq] at e
  rw [Mor.monic_iff_ker]
  apply ((hc.read hm B).hom_epic.seq h).pull_injective
  rw [e, Mor.pull_bot]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig

open scoped Ac
open ArithmeticIntersections Arith FundamentalCurve Vertical Tower
variable [Serre.Available.{0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas} [A.Valid]
  {I : Type} [Finite I] {x : I}

variable (D : Rig A)
variable {u v : ℝ}
variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI]

omit [Serre.Available] in
lemma preimage (hu : 0 < u) (h : u ≤ v) (x : I) (f : Profile T.K) :
    (T.prod I).pre (A.rad prime hu.le (hu.le.trans h))
      (A.kernel x (hu.le.trans h) f) = A.kernel x hu.le f := by
  rw [A.kernel_axis, A.kernel_axis, ← RawPP.Hom.app_pre]
  congr 1
  apply T.D.sub.incl.injective
  rw [RawPP.Hom.app_pre]
  exact A.isTape.label.kernel_rad_pull A.isTape.tape
    (show prime ∈ A.tape.uses by rw [A.uses]; trivial) hu.le h _

omit [Serre.Available] in
lemma star_pre (hu : 0 < u) (h : u ≤ v) (p : Pattern T x) :
    (T.prod I).pre (A.rad prime hu.le (hu.le.trans h))
      (Vertical.star A _ p) = Vertical.star A _ p := by
  unfold Vertical.star
  rw [PP.pre_finset_inf]
  simp only [preimage hu h]

variable (p : Label x (Level.full (T := T)) .loss) (X : B.R.N)

lemma pre_wire (hu : 0 < u) (h : u ≤ v) :
    let s := (D.scene x).seat
    let shade := ((D.scene x).bundle X).dark ((D.scene x).line p)
    (s.wire.map (A.rad prime hu.le (hu.le.trans h) ▷ₐ X)).pull
      ((D.cohom x).wireCutLeft (hu.trans_le h) shade) =
      (D.cohom x).wireCutLeft hu shade := by
  intro s shade
  unfold shade

  apply (D.horizon x).injective
  refine ((D.horizon x).app_pre (A.rad prime hu.le (hu.le.trans h) ▷ₐ X) _).trans ?_
  rw [D.horizon_app, D.horizon_app, (D.claims x).atoms, (D.claims x).atoms]
  exact ((T.prod I).ten.cyl_pre X _ _).symm.trans (by rw [star_pre hu h])

lemma pre_section (hu : 0 < u) (h : u ≤ v) :
    let s := (D.scene x).seat
    let shade := ((D.scene x).bundle X).dark ((D.scene x).line p)
    (s.wire.map (A.rad prime hu.le (hu.le.trans h)) ▷ₐ s.wire X).pull
      ((D.cohom x).cut (hu.trans_le h) ((s.ciso X).inv.push shade)) =
      (D.cohom x).cut hu ((s.ciso X).inv.push shade) := by
  intro s shade
  have e := congrArg (s.wire.mul _ _).hom.pull (D.pre_wire p X hu h)
  have n := s.wire.mul_nat (A.rad prime hu.le (hu.le.trans h)) (aid X)
  rw [AF.map_aid] at n
  unfold Cohom.wireCutLeft at e
  rw [← Mor.seq_pull, ← n, Mor.seq_pull, (IsoA.hom_monic _).pull_push,
    (IsoA.hom_monic _).pull_push] at e
  exact e

omit [Serre.Available] [LevelSourceAPI] in
lemma red_ker_dark {R : Arith} (Y : R.Bundle) {w : R.UnitForm} (h : w ≤ 0) :
    ((red w).app Y.obj).ker = Y.dark w := by
  rw [red_ker, Y.eclipse_top h]

/-- If reduction at width u is already an isomorphism on sections,
the smaller radix step on reduced sections is monic. -/
lemma radial (hu : 0 < u) (n : (D.scene x).line p ≤ 0) :
    let w := (D.scene x).line p
    let s := (D.scene x).seat
    let Y := s.i (s.wire X)
    (((D.cohom x).H0 u).map ((red w).app Y)).IsIso →
    (((D.cohom x).rad0 prime 0 u).app (reduce w Y)).Monic := by
  intro w s Y h
  have := (D.geo x).complete
  refine spin (D.geo x).good (D.geo x).koszul ((red w).app Y) hu h.epic ?_
  have e : ((red w).app Y).ker =
      (s.ciso X).inv.push (((D.scene x).bundle X).dark w) := by
    rw [← red_ker_dark _ n, ← IsoA.pull_eq_push]
    have t := congrArg Mor.ker ((red w).natural (s.ciso X).hom)
    rw [Mor.ker_seq] at t
    exact (((reduce w).iso (s.ciso X)).hom_monic.ker_seq _).symm.trans t.symm
  rw [e]
  exact D.pre_section p X hu (by linarith)

theorem ready : D.Ready := by
  intro m hm
  obtain ⟨f,rfl⟩ : ∃ f : Profile T.K, f.mass = m :=
    ⟨Profile.slab 0 1 m, by simp [Profile.mass_slab, hm.le]⟩
  exact ⟨{
    u x := D.soloLine x f
    clean x := D.clean x f
    ideal he := D.ideal f he
    radial x Y := D.radial _ Y hm (D.solo_nonpos x f)
  }⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig
