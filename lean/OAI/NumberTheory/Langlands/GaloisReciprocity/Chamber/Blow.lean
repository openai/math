module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Organ
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Organ.Stop.Echo
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.SoftGaussian
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Pressure by finite maximization

A pedalled stop counts steps starting at zero. A pedal retains activation
at radius (steps+1)*b plus quantitative estimates; see `Stop.Pedal`.
Build, in the ultrapower, a stopped sample maximizing step count pointwise.
If it still has a loud high-panel motion, applying the projector for that panel
produces a new pedalled stop. The step maximum is just on Nat.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Blow

open Analysis.Langlands
open Pitch _root_.Filter Organ

variable {I : Type} {U : UFrame I} {s : Frame U}

def width (s : Frame U) (i) := (s i).M * (s i).M^1010

/-- Gaussian clipping at our fixed radius. -/
lemma silk {S : I → Static} {A : I → Alphabet} (x : ∀ i, (S i).Flag (A i))
    (h : ∀ᶠ i in U.f, ∃ v ≤ (s i).M^2020, Hum (x i) v) : s.Soft (width s) x := by
  refine s.soft_gaussian (r := fun i => (s i).M^1010) (by growth [s.huge])
    (by growth unfold [Frame.M] [s.huge]) ?_
  filter_upwards [h] with i hi
  obtain ⟨v,l,a⟩ := hi
  exact ⟨_,a.law, by rw [Real.coe_toNNReal _ a.nonneg, ← pow_mul]; exact l⟩

private lemma wm (s : Frame U) : Moderate s.M (U.cls (width s)) := by
  growth unfold [width, Frame.M] [s.huge]

variable {g : I → Geo} {o : ∀ i, Organ (g i)} {S : Set Nat.Primes} {b : I → ℝ}

structure Fan (s : Frame U) {g : I → Geo} (o : ∀ i, Organ (g i))
    (S : Set Nat.Primes) (b : I → ℝ) : Prop where
  h : ∀ᶠ i in U.f, 1024 ≤ (s i).M ∧ (o i).Sound (s i) S ∧ (g i).F.SlotLaw
  pj : Projector s g S (fun _ => 1) 1 (width s) b

variable (f : Fan s o S b)
include f

private lemma seed :
    ∃ a : ∀ i, (o i).Stop, ∀ᶠ i in U.f, (a i).Pedal (s i) (b i) 0 := by
  have soft : s.Soft (width s) (fun i => (o i).seed (s i)) := by
    refine silk _ ?_
    filter_upwards [f.h] with i h
    exact ⟨_, by growth [h.1, h.2.1.small_Y], (o i).T.hum_heat _ _⟩
  obtain ⟨x, act, neg⟩ := f.pj.seed _ soft
  have err : ∀ᶠ i in U.f,
      dist (x i) ((g i).F.board.play ((o i).seed (s i))) ≤ 1/(s i).M^1005 := by
    growth unfold [Frame.M] [neg, s.huge]
  refine ⟨fun i => Stop.start _ (x i), ?_⟩
  filter_upwards [f.h, err, act] with i h he ha
  exact Stop.start_pedal h.1 h.2.1 h.2.2 he ha

private lemma bath : s.Soft (width s) (fun i => (o i).d) := by
  apply silk
  filter_upwards [f.h] with i h
  obtain ⟨v,u,vv⟩ := h.2.1.hum
  exact ⟨_, by growth [u,h.1], vv⟩

private lemma tag (a : ∀ i, (o i).Stop) {t : I → ℝ}
    (ht : ∀ᶠ i in U.f, |t i| ≤ (s i).M^1000) :
    s.Soft (width s) (fun i => (o i).T.tag (a i).port (t i)) := by
  apply silk
  filter_upwards [f.h, ht] with i h he
  exact ⟨_, by growth [h.1, h.2.1.small_Y, he], (o i).T.hum_tag _ _⟩

private lemma safe (a : ∀ i, (o i).Stop) :
    s.Safe (fun i => (a i).pulse (s i)) (width s) := by
  refine ⟨.of_forall (fun _ => ⟨mh0, mh1⟩), bath f,
    tag f a (t := fun i => (s i).M^1000) (by growth [s.huge]),
    tag f a (t := fun i => -((s i).M^1000)) (by growth [s.huge]), ?_⟩
  apply silk
  filter_upwards [f.h] with i h
  exact ⟨0, by growth [h.1], Hum.zero (by simp)⟩

variable {a : ∀ i, (o i).Stop} {n : I → ℕ}
variable (hp : ∀ᶠ i in U.f, (a i).Pedal (s i) (b i) (n i))
include hp

private lemma radius : Moderate s.M (U.cls fun i => (n i + 1) * b i) := by
  have h : ∀ᶠ i in U.f, (n i : ℝ) ≤ (s i).M^206 := by
    filter_upwards [hp, f.h] with i p u using p.count u.1
  growth unfold [Frame.M] [f.pj.moderate, s.huge, h]

private lemma rear : s.Tame (fun i => (a i).back) := by
  refine ⟨width s, wm s, silk _ ?_⟩
  filter_upwards [hp, f.h] with i p u
  obtain ⟨v,c,h⟩ := p.soft_back u.1 u.2.1
  exact ⟨_, by growth [c,u.1], h⟩

private lemma loud {H : I → Box} (hh : s.High H)
    (hi : ∀ᶠ i in U.f, 1/(s i).M < (a i).hi (H i)) :
    ∀ᶠ i in U.f, ∃ q : (o i).Stop, q.Pedal (s i) (b i) ((n i) + 1) := by
  obtain ⟨z,act,tr⟩ := f.pj.pulse _ (radius f hp) (hp.mono fun _ p => p.act) hh (safe f a)
  have e := Stop.echo tr f.h hp hh ⟨_,wm s,bath f⟩ (bath f) act (rear f hp)
    ⟨_,wm s, tag f a (by growth [s.huge])⟩ ⟨_,wm s, tag f a (by growth [s.huge])⟩
  filter_upwards [f.h,hp,hi,e] with i h p r echo
  exact ⟨_, p.strike h.1 h.2.1 h.2.2 r.le echo⟩

omit hp

private lemma peak :
    ∃ (n : I → ℕ) (a : ∀ i, (o i).Stop),
      (∀ᶠ i in U.f, (a i).Pedal (s i) (b i) (n i)) ∧
      (∀ᶠ i in U.f, ¬∃ q : (o i).Stop, q.Pedal (s i) (b i) ((n i)+1)) := by
  classical
  obtain ⟨q, h⟩ := seed f
  let P (i k) := ∃ z : (o i).Stop, z.Pedal (s i) (b i) k
  let n (i) := Nat.findGreatest (P i) ⌈(s i).M^206⌉₊
  have hpeak : ∀ᶠ i in U.f, P i (n i) :=
    h.mono fun i hi => Nat.findGreatest_spec (Nat.zero_le _) (show P i 0 from ⟨_,hi⟩)
  have ne (i) : Nonempty (o i).Stop := ⟨q i⟩
  obtain ⟨r,hr⟩ := U.eventually_exists.mp hpeak
  refine ⟨n,r,hr,?_⟩
  filter_upwards [f.h] with i hi
  rintro ⟨w,p⟩
  have e := p.count hi.1
  have k : n i+1 ≤ ⌈(s i).M^206⌉₊ := by exact_mod_cast e.trans (Nat.le_ceil _)
  exact (Nat.not_succ_le_self _) (Nat.le_findGreatest k (show P i _ from ⟨_,p⟩))

private lemma muted :
    ∃ a : ∀ i, (o i).Stop,
      s.Grounded g (fun i => (a i).y) ∧ ∀ᶠ i in U.f, (a i).Muted (s i) := by
  obtain ⟨n,a,hp,stop⟩ := peak f
  refine ⟨a,⟨_,radius f hp,hp.mono fun _ p => p.act⟩,?_⟩
  have hi : ∀ᶠ i in U.f, ∀ H, (s i).High H → (a i).hi H ≤ 1/(s i).M := by
    rcases isEmpty_or_nonempty Box with hem|hne
    · exact .of_forall fun _ H => isEmptyElim H
    refine U.eventually_forall.mpr fun H => Ultrafilter.eventually_imp.mpr fun hh => ?_
    by_contra err
    have bad : ∀ᶠ i in U.f, 1/(s i).M < (a i).hi (H i) := by
      simpa using Ultrafilter.eventually_not.mpr err
    obtain ⟨_,no,yes⟩ := (stop.and (loud f hp hh bad)).exists
    exact no yes
  filter_upwards [hp, f.h, hi] with i p h u using p.muted h.1 u

omit f

public theorem pressure [PNT.PrimeTheorem] [Projection] : Blower where
  mute {I U} s {g} o {S} gs budget cof good hs := by
    obtain ⟨b,pj⟩ := Projection.get s _ _ _ _ _ gs budget cof good PNT.PrimeTheorem.asymptotic
      (by simp) (by growth unfold [width] [s.huge]) (wm s)
    refine muted (b := b) ⟨?_, pj⟩
    have h : ∀ᶠ i in U.f, 1024 ≤ (s i).M := by growth [s.huge]
    filter_upwards [h, hs, gs] with i m j hg using ⟨m,j,hg.toSlotLaw⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Blow
