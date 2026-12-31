module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue.Fusion
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.OK
import OAI.CategoryTheory.Langlands.SwapRight

/-!
# Fusion of ready twists at good primes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue

open CategoryTheory.Langlands

open ArithmeticIntersections GaloisReciprocity _root_.MeasureTheory Filter OrderDual

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
  {P : k.Peeler} {F : Surface K S} {D : LowDeck k b F}

open Arith Seat
open scoped Topology NNReal

variable {A : Alphabet} {T : Twist b A} {X Y : Shape K}

open scoped Ac

private theorem tensor_probe_iso {C : Ac} [SemTensor C] (w : C) {x y x' y' : C}
    {f : Mor x y} {g : Mor x' y'} (hf : (f ▷ₐ w).IsIso) (hg : (g ▷ₐ w).IsIso) :
    ((f ⊗ₐ g) ▷ₐ w).IsIso := by
  have l : ((f ▷ₐ x') ▷ₐ w).IsIso := by
    refine Mor.IsIso.of_seq_left ?_ (tSwapRight y x' w).hom_isIso
    rw [tSwapRight_nat]
    exact IsoA.hom_isIso _ |>.seq ((tRight _).map_isIso hf)
  have r : ((y ◁ₐ g) ▷ₐ w).IsIso := by
    refine Mor.IsIso.of_seq_left ?_ (tAssoc y y' w).hom_isIso
    rw [tAssoc_nat]
    exact IsoA.hom_isIso _ |>.seq ((tLeft _).map_isIso hg)
  have c := l.seq r
  rw [tMap_seq_tMap, tMap_seq_tMap, Mor.aid_seq, Mor.aid_seq, Mor.seq_aid] at c
  exact c

abbrev view (M : R.Bundle) : Frame M.gen := ⟨M.obj, M.iso, M.isBundle⟩
abbrev plain (b : MountOp S R) (A) : Twist b A := view (b.r.tile A)

variable {B : Alphabet} {U : Twist b B}

@[implicit_reducible]
def joint (T : Twist b A) (U : Twist b B) : Twist b (A.prod B) :=
  view ((T.bundle.tensor U.bundle).reframe (b.r.mulIso A B).bdlGen)

theorem couple_joint (T : Twist b A) (U : Twist b B) : Couple T U (joint T U) := by
  let M := T.bundle.tensor U.bundle
  let i := (b.r.mulIso A B).bdlGen
  change M.Fits (M.reframe i) i
  refine ⟨⟨aid M.obj, ?_⟩, ⟨aid M.obj, ?_⟩⟩
  · rw [Bundle.map_to_reframe, Bundle.map_aid, Mor.aid_seq]
  · rw [Bundle.map_from_reframe, Bundle.map_aid, Mor.seq_aid]

structure Primed (k : Seat R K) (T : Twist b A) : Prop where
  neutral : T.bundle.Neutral
  same (p : Nat.Primes) (hp : K.good p) :
    SameAt (k.P.place p) (b.r.tile A) T.bundle (.refl _)

theorem primed_plain (A) : Primed k (plain b A) where
  neutral := b.r.neutral A
  same p hp := by
    let M := b.r.tile A
    change SameAt _ M M _
    have hz a c := ((k.P.place p).reduce a c).map_isIso (Mor.IsIso.aid M.obj)
    have hn : (M.map M (aid M.obj)).IsIso := by rw [M.map_aid]; exact .aid _
    exact ⟨M, _, _, hn, hn, Mor.seq_aid _, hz, hz⟩

theorem Primed.joint_ok [NeutralTensor R] (ht : Primed k T) (hu : Primed k U) :
    Primed k (joint T U) where
  neutral := (ht.neutral.tensor hu.neutral).reframe _
  same p hp := by
    obtain ⟨L, l, l', hl, hl', el, rl, rl'⟩ := ht.same p hp
    obtain ⟨M, m, m', hm, hm', em, rm, rm'⟩ := hu.same p hp
    simp only [IsoA.refl_hom, Mor.seq_aid] at el em
    let i := b.r.mulIso A B
    let N := (b.r.tile A).tensor (b.r.tile B)
    change SameAt _ _ ((T.bundle.tensor U.bundle).reframe i.bdlGen) _
    refine ⟨L.tensor M, (l ⊗ₐ m) ≫ₐ i.bdlObj.hom, l' ⊗ₐ m', ?_, ?_, ?_, ?_, ?_⟩
    · rw [Bundle.map_seq _ N _, Bundle.map_tensor]
      exact (hl.iso.tensor hm.iso).hom_isIso.seq i.bdlGen.hom_isIso
    · rw [Bundle.map_to_reframe, Bundle.map_tensor]
      exact (hl'.iso.tensor hm'.iso).hom_isIso.seq i.bdlGen.hom_isIso
    · rw [IsoA.refl_hom, Mor.seq_aid, Bundle.map_seq _ N _,
        Bundle.map_to_reframe, Bundle.map_tensor, Bundle.map_tensor, el, em]
      rfl
    · intro a c
      rw [AF.map_seq]
      exact (tensor_probe_iso ((k.P.place p).window a c) (rl a c) (rm a c)).seq
        (((k.P.place p).reduce a c).map_isIso i.bdlObj.hom_isIso)
    · exact fun a c => tensor_probe_iso ((k.P.place p).window a c) (rl' a c) (rm' a c)

theorem Primed.ready (h : Primed k T) (good : ∃ p, K.good p) : Ready T where
  neutral := h.neutral
  span := by
    obtain ⟨p,hp⟩ := good
    obtain ⟨M,l,r,hl,_,e,_⟩ := h.same p hp
    rw [IsoA.refl_hom, Mor.seq_aid] at e
    exact ⟨M,l,r,hl,e.symm⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Glue
