module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Stud
public import OAI.NumberTheory.Langlands.SplitBuild
import OAI.NumberTheory.Langlands.SegmentSat

import OAI.NumberTheory.Langlands.SatArrow

/-!
# Synthesizing the output direct sum
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open ArithmeticIntersections Arith
open scoped Ac

namespace Micro
variable {R : Arith} {X Y Z : R.G} (L : Form X) (M : Form Y) (N : Form Z)

abbrev Fed (i : Mor X Y) := Spans M L i (aid _)

lemma into_sum :
    Fed L (L.bip M) bip.inl ∧ Fed M (L.bip M) bip.inr := by
  induction L using Form.induction
  induction M using Form.induction
  rename_i A B
  rw [Bundle.bip_form]
  constructor
  · exact ⟨(bip.short_inl ..).monic, fun x => ⟨x,by simp⟩,
      (A.segment_mono_iff (A.bip B) _).mpr ⟨bip.inl,A.map_inl B,(bip.short_inl ..).satMono⟩⟩
  · exact ⟨(bip.short_inr ..).monic, fun x => ⟨x,by simp⟩,
      (B.segment_mono_iff (A.bip B) _).mpr ⟨bip.inr,A.map_inr B,(bip.short_inr ..).satMono⟩⟩

variable {L M N}

lemma chain {i : Mor X Y} {j : Mor Y Z} (h : Fed L M i) (k : Fed M N j) :
    Fed L N (i ≫ₐ j) := by
  refine ⟨h.left.seq k.left,h.right,?_⟩
  have e : Sq.mono _ (h.left.seq k.left) = (Sq.mono _ k.left).seq (.mono _ h.left) := by
    ext x y; simp [Sq.seq_has]
  change N.Segment _ (Sq.mono _ (h.left.seq k.left))
  rw [e]
  exact k.segment.seq h.segment

end Micro

open scoped Ac
open ArithmeticIntersections Filter Topology Var Arith Mirror
variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
/-- External cable array. -/
structure Loom {ι : Type} (J : ι → Clear U R) where
  hub : Clear U R
  split : Split (amber U R hub) ι
  leg (i : ι) : Mor (amber U R (J i)) (amber U R hub)
  monic (i) : (leg i).Monic
  clean (i) : (Socket.pin (J i)).Clean (Socket.pin hub) (leg i)
  range (i) : (leg i).range = split.block i

namespace Loom

def nil (J : Fin 0 → Clear U R) : Loom J where
  hub := 0
  split := .zero _ _
  leg i := Fin.elim0 i
  monic i := Fin.elim0 i
  clean i := Fin.elim0 i
  range i := Fin.elim0 i

private lemma legs (A B : Clear U R) :
    (Socket.pin A).Clean (Socket.pin (bip A B)) (bip.inl (X := amber U R A) (Y := amber U R B)) ∧
    (Socket.pin B).Clean (Socket.pin (bip A B)) (bip.inr (X := amber U R A) (Y := amber U R B)) := by
  have h := (amber U R).bipIso_inl_inv A B
  have k := (amber U R).bipIso_inr_inv A B
  erw [amber_bip,IsoA.refl_inv,Mor.seq_aid] at h k
  exact ⟨Socket.pin_clean.mpr ⟨_,h.symm⟩, Socket.pin_clean.mpr ⟨_,k.symm⟩⟩

section
variable {C : Ac} [Abel C] {X Y : C}
omit [Serre.Available.{0}]

private lemma left :
    (bip.inl : Mor X (bip X Y)).range = (⊤ : Sb X).prod ⊥ := by
  ext z
  simp
  constructor
  · rintro ⟨_,rfl⟩; simp
  · exact fun h => ⟨bip.fst.act z,by apply bip.el_ext <;> simp [h]⟩

private lemma right (S : Sb Y) :
    (bip.inr : Mor Y (bip X Y)).push S = (⊥ : Sb X).prod S := by
  ext z
  simp
  constructor
  · rintro ⟨_,h,rfl⟩; simpa
  · rintro ⟨h,k⟩
    exact ⟨_, k,by apply bip.el_ext <;> simp [h]⟩
end

variable {n : ℕ} (J : Fin (n+1) → Clear U R) (l : Loom (J ∘ Fin.succ))

abbrev addBox := bip (amber U R (J 0)) (amber U R l.hub)

def row (i) : Mor (amber U R (J i)) (addBox J l) :=
  Fin.cases bip.inl (fun j => l.leg j ≫ₐ bip.inr) i

def slots : Split (addBox J l) (Fin (n+1)) :=
  (Split.single _ 0).prod (l.split.map Fin.succ)

lemma base : row J l 0 = bip.inl := rfl

lemma step (i : Fin n) : row J l i.succ = (l.leg i ≫ₐ bip.inr) := by simp [row]

lemma range_slots (i) : (row J l i).range = (slots J l).block i := by
  rw [slots,Split.block_prod,Split.block_map,Split.block,Split.part_single]
  induction i using Fin.cases with
  | zero =>
    rw [base,left,ite_eq_left (by simp),show Fin.succ ⁻¹' ({0} : Set (Fin (n+1))) = ∅ by ext; simp,
      l.split.part_empty]
  | succ i =>
    erw [step,Mor.range_seq,l.range,right,ite_eq_right (by simp [eq_comm]),
      show Fin.succ ⁻¹' {i.succ} = {i} by ext; simp]
    rfl

def longer : Loom J where
  hub := bip (J 0) l.hub
  split := slots J l
  leg := row J l
  monic i := by
    induction i using Fin.cases with
    | zero => exact (bip.short_inl (amber U R (J 0)) (amber U R l.hub)).monic
    | succ i => erw [step]; exact (l.monic i).seq (bip.short_inr ..).monic
  clean i := by
    induction i using Fin.cases with
    | zero => exact (legs (J 0) l.hub).1
    | succ i => erw [step]; exact (l.clean i).seq (legs (J 0) l.hub).2
  range := range_slots J l
end Loom

variable [U.CI] {N : Ac.{0}} [Tensor N] [TopologicalSpace G]
variable {M : ModeAlg} {π : TimeGroup G → M.Mat}
variable {b : Rack N U R} {r : Rig M b} {H : r.stage.Horizons}

namespace Transceiver

variable (t : Transceiver D π H)
variable {n : ℕ} {J : Fin n → Clear U R}

structure Nets (l : Loom J) (F : ∀ i, t.A.Form (amber U R (J i))) (L : t.A.Form (amber U R l.hub)) :
    Prop where
  fed (i) : Micro.Fed (F i) L (l.leg i)
  zero : (∀ i, (F i).deg = 0) → L.deg = 0

structure Assembles (l : Loom J) : Prop where
  hush : t.Nets l (fun i => t.hush (J i)) (t.hush l.hub)
  play (o : ∀ i, Port D (J i)) :
    (∀ i, (o i).Valid) → (∀ i, (o i).c = t.bench.ampl) →
    ∃ p : Port D l.hub, p.Valid ∧ p.c = t.bench.ampl ∧
      t.Nets l (fun i => t.form (o i)) (t.form p) ∧
      ∀ z k, Pace U z k →
        t.Nets l (fun i => t.form ((o i).move z)) (t.form (p.move z))

private lemma addBox (J : Fin (n+1) → Clear U R) (l : Loom (J ∘ Fin.succ))
    (F : ∀ i, t.A.Form (amber U R (J i))) {L}
    (h : t.Nets l (fun i => F i.succ) L) :
    t.Nets (l.longer J) F ((F 0).bip L) where
  fed i := by
    change Micro.Fed (F i) ((F 0).bip L) (l.row J i)
    induction i using Fin.cases with
    | zero => exact (Micro.into_sum (F 0) L).1
    | succ i => erw [l.step]; exact Micro.chain (h.fed i) (Micro.into_sum (F 0) L).2
  zero k := by erw [Form.deg_bip,k,h.zero (fun _ => k _),add_zero]

lemma assemble (J : Fin n → Clear U R) : ∃ l : Loom J, t.Assembles l := by
  induction n with
  | zero =>
    have nets (F L) : t.Nets (Loom.nil J) F L :=
      ⟨fun i => Fin.elim0 i, fun _ => Dialect.dead_deg _⟩
    refine ⟨_, nets _ _,fun _ _ _ => ?_⟩
    exact ⟨_,t.law.zero t.bench.ampl, rfl,nets _ _, fun _ _ _ => nets _ _⟩
  | succ n ih =>
    obtain ⟨l,q⟩ := ih (J ∘ Fin.succ)
    refine ⟨l.longer J,?_,?_⟩
    · erw [t.hush_bip (J 0) l.hub]
      exact t.addBox _ _ _ q.hush
    · intro o h e
      obtain ⟨p,v,c,w,u⟩ := q.play (fun i => o i.succ) (fun _ => h _) (fun _ => e _)
      have k := (e 0).trans c.symm
      refine ⟨_,t.law.plus (h 0) v k,e 0,?_,?_⟩
      · erw [t.plus _ _ (h 0) v k]
        exact t.addBox _ _ _ w
      · intro _ _ a
        erw [t.moving_plus (h 0) v k a]
        exact t.addBox _ _ _ (u _ _ a)

end Transceiver

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
