module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Rehearse
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.DualOK.Dual
import OAI.NumberTheory.Langlands.GaloisReciprocity.Screen.AdjoinPair
import OAI.NumberTheory.Langlands.Biscore.BiscorePair
import OAI.NumberTheory.Langlands.Biscore.BiscoreSplit
import OAI.NumberTheory.Langlands.Tune

/-! Safe and Twin laws for velocity voices, independent of bin choice. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch _root_.Filter
open scoped _root_.Topology

variable {I : Type} {U : UFrame I}
variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E} {s : Frame U}

def SafePair {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    (Y D C : Score2 L) : Prop :=
  D+C = 0 ∧ D.pair Y + C.pair Y = 0

lemma SafePair.clip {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {Y D C : Score2 L} (h : SafePair Y D C) (r) :
    SafePair (Pitch.clip r Y) D C := by
  let b : Biscore L := ⟨_,_,congrArg Score2.toScore h.1⟩
  have k := (Biscore.respects_iff_pair (P := b) D.l2 C.l2 Y.l2).mpr h.2
  refine ⟨h.1, (Biscore.respects_iff_pair (P := b) D.l2 C.l2 (Pitch.clip r Y).l2).mp ?_⟩
  intro t
  simp [Pitch.clip,Score.ge_constant]
  split_ifs <;> simp [b.splits_top,b.splits_bot,k t]

lemma SafePair.run {S : Static} {A B} (p : Port A B)
    {Y D C : S.Flag A} (h : SafePair Y D C) :
    SafePair (S.run p Y) (S.run p D) (S.run p C) :=
  ⟨by rw [← Rack.run_add,h.1,Rack.run_zero], by rw [Rack.pair_run,Rack.pair_run,h.2]⟩


lemma SafePair.adjoin {S : Static} (X : Screen S) {A B} (F : X.Flag A)
    {Y D C : S.Flag B} (h : SafePair Y D C) :
    SafePair (X.adjoin F Y) (X.adjoin 0 D) (X.adjoin 0 C) := by
  constructor
  · rw [← Screen.adjoin_add,h.1]; simp
  have e : D.mean + C.mean = 0 := by
    rw [← Score.mean_add D.l2.l1 C.l2.l1,← Score2.toScore_add,h.1]
    simp
  rw [Screen.pair_adjoin,Screen.pair_adjoin]
  simp
  linear_combination X.rank * h.2 + F.toScore.mean * e

namespace Podium
variable {ι : Type} [Finite ι] {z : Choir m s ι} {p : Podium z}

variable {D C : p.b.Marker}

lemma marker_safe (i) (k : (p.X i).Sound)
    (h : SafePair (p.b.bath i) (D i) (C i)) :
    SafePair (p.base i) (p.see (p.b.marker D) i) (p.see (p.b.marker C) i) := by
  rw [p.see_marker D k, p.see_marker C k]
  exact ((h.run _).clip _).adjoin _ _

lemma twins_raw (i) (k : (p.X i).Sound) (t)
    (h : p.b.bath i + (D i).scale t = p.b.bath i + (C i).scale t) :
    p.bass i + (p.see (p.b.marker D) i).scale t =
      p.bass i + (p.see (p.b.marker C) i).scale t := by
  rw [p.see_marker D k,p.see_marker C k,bass,Stage.base,bass_shift,bass_shift]
  congr 1
  simpa [Choir.bath,Flute.bath] using!
    congrArg ((z.g i).S.run (.left _ (z.pad i))) h

end Podium

lemma Modem.dual (m : Modem E) : DualOK m.R := by
  have h : 1 < Nat.card (ResRing m.θ.v.Comp m.k) :=
    Finite.one_lt_card_iff_nontrivial.mpr m.digit
  rw [ResRing.card] at h
  have : NeZero m.k := ⟨fun e => by rw [e,pow_zero] at h; exact lt_irrefl _ h⟩
  exact DualOK.resRing _ _

variable [Gr.VelocityKit] {ι : Type} [Fintype ι]

namespace Podium
variable {z : Choir m s ι} {p : Podium z}

lemma Screened.tunes {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {b} (x : p.Screened L b) :
    x.voice.Tuned m.d := by
  have ok (D : p.b.Marker) : x.Ok (p.b.marker D) := x.voice.ok_const (fun _ _ _ => rfl)
  refine ⟨m.dual,z.rates _,?_,?_⟩
  · intro D C v w h k t ht a
    have e : x.a.vel (p.see (p.b.marker D)) = x.a.vel (p.see (p.b.marker C)) := by
      refine x.tuned.twin (x.warm.approx h) (x.warm.approx k)
        p.bass_gap ht (tendsto_const_nhds.congr' ?_)
      filter_upwards [a,x.warm.sound] with i d e
      exact (dist_eq_zero.mpr (twins_raw i e.1 t d)).symm
    have u := x.write (ok _) h
    rw [e] at u
    exact u.unique x.tuned.toSound (x.write (ok _) k)
  · intro D C v w h k a
    refine x.opposed (ok _) (ok _) h k ?_
    have r := (a.and x.warm.sound).mono fun i b => marker_safe (D:=D) (C:=C) i b.2.1 b.1
    refine x.tuned.vel_safe (x.warm.approx h) (x.warm.approx k) ?_ r
    exact x.tuned.fit.mono fun i e j => Or.inr (Or.inr ⟨_,e.stair_eq j⟩)

variable (p)

def Reads (D C : p.b.End) (b : I → Bins) : Prop :=
  ∀ {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] (x : p.Screened L b),
    x.voice.ok D → x.voice.ok C →
    Gr.RightLimit U (p.pitchfork D C) ((x.voice.out D).pair (x.voice.out C))

lemma reads {D C : p.b.End} {v w} (h : p.b.Gauss D v) (k : p.b.Gauss C w) :
    ∀ᶠ b in Bins.many U, p.Reads D C b := by
  by_cases a : p.Warm ∧ Gr.MassOne U p.L
  · have hd := a.1.approx h
    have hc := a.1.approx k
    refine (Gr.many_tracks a.2 a.1.bounded hd hc).mono fun b st => ?_
    intro L _ _ _ x d c
    have e : (x.voice.out D).pair (x.voice.out C) = _ := x.pair d c h k
    rw [e,← x.tuned.dPair_eq hd hc st]
    have t := hd.tame a.2
    exact pitchfork_limit t (Gr.angular _ t (hc.tame a.2))
  · exact .of_forall fun _ _ _ _ _ x => (a ⟨x.warm,x.tuned.mass⟩).elim

end Podium

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
