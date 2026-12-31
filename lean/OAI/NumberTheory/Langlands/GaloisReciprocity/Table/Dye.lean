module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Trio.Hear
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Service
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Atlas.Print
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Bell.BellCuts

/-!
# Voices as readable letters
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open GaloisReciprocity.Chamber
variable {I : Type} {U : UFrame I} {R : Type} [CommRing R] {k : ℕ} {b : Rig U R (Pen k)}

open ProbabilityTheory ArithmeticIntersections
variable {t : Terrain} {A : Arith} [A.Full] {P : PrimePlaces A} {L : ℝ} {T : ETape P L}
  [Finite R] {c : Nat.Primes → ℤ → R} {r : ℝ} {X : Precursor t T b}

namespace Trio

variable {M : Type} [CompleteLattice M] [Ranked M] [CutOK M]

def tail (v z : ℝ) := (gaussianReal 0 v.toNNReal).real (Set.Ici z)

lemma tail_eq {F : Score2 M} {v} (h : Hum F v) (z) :
    rk (F.ge z) = tail v z := by rw [← Score.law_real_Ici,h.law]; rfl

omit [Finite R] in
lemma bell (d : Trio b M) {F : Score2 M} {v} (h : Hum F v) : Bell F.toScore v :=
  ⟨h.nonneg, by simpa [d.V.rank] using h.law⟩

omit [Finite R] in
lemma Frame.bell {d : Trio b M} {tag v p} (h : d.Frame tag v p) : Bell p.pos v :=
  h.pos ▸ d.bell (d.fixed_normal h.pos_normal)

lemma Live.bell [Nontrivial R] {d : Trio b M} {n} (h : d.Live r n) (g a u m) :
    Bell (h.heard g a u m).pos 1 := h.pos g a u m ▸ d.bell (h.row _)

end Trio

namespace Precursor.Laws

open Trio

variable (h : X.Laws r c)

include h in
lemma fixed {D v} (e : normal b D v) (hv : 0 < v) (z) : (X.fixed D z).Fixed :=
  ⟨_, ⟨fun i => tail_eq ((X.d i).fixed_normal e) z,
    fun i s _ => tail_eq ((X.w i s).fixed_normal e) z⟩, h.backed e hv z⟩

include h in
lemma row_mobile (g z) : (X.row g z).Mobile where
  size := ⟨_, fun i => tail_eq ((h.dry i).live.row g) z,
    fun i s j => tail_eq (((h.wet i s).live j).row g) z⟩
  travels := h.row_travels ..
  bill := h.row_bill g z

include h in
lemma col_mobile (g z) : (X.col g z).Mobile where
  size := ⟨_, fun i => tail_eq ((h.dry i).live.col g) z,
    fun i s j => tail_eq (((h.wet i s).live j).col g) z⟩
  travels := h.col_travels ..
  bill := h.col_bill g z

section Border
variable {tag : ℝ → Original b} {v : ℝ} {F : ∀ i : Page t L, Biscore (Table.dry T i)}
  (hf : ∀ i, (X.d i).Frame tag v (F i))

include hf
omit [Finite R] in
lemma pos_g (z) : (X.fixed (tag 1) z).g = fun i => (F i).pos.ge z :=
  funext fun i => congrArg (fun y => y.ge z) (hf i).pos

omit [Finite R] in
lemma neg_g (z) : (X.fixed (tag (-1)) z).g = fun i => (F i).neg.ge z :=
  funext fun i => congrArg (fun y => y.ge z) (hf i).neg

variable [Nonempty (Page t L)]
include h

lemma noble_pair (hv : 0 < v) (z) : (X.fixed (tag 1) z).Noble ∧
    (X.fixed (tag (-1)) (-z)).Noble := by
  obtain ⟨j⟩ := ‹Nonempty (Page t L)›
  have e := h.fixed (hf j).pos_normal hv z
  have f := h.fixed (hf j).neg_normal hv (-z)
  have k : (X.fixed (tag 1) z).Dry (X.fixed (tag (-1)) (-z)) := by
    intro i
    rw [pos_g hf, neg_g hf]
    exact (hf i).bell.compl hv _
  exact ⟨⟨e,_,f,k⟩,f,_,e,fun i => (k i).symm⟩

lemma noble_pos (hv : 0 < v) (z) : (X.fixed (tag 1) z).Noble :=
  (h.noble_pair hf hv z).1

lemma noble_neg (hv : 0 < v) (z) : (X.fixed (tag (-1)) z).Noble := by
  simpa using (h.noble_pair hf hv (-z)).2

lemma ready {a : Atlas T (Table.dry (t:=t) T)} (s : Letter.Service a) :
    Atlas.Ready a.LitUp F v := by
  obtain ⟨j⟩ := ‹Nonempty (Page t L)›
  have bell i := (hf i).bell
  rcases (bell j).1.lt_or_eq with hv|rfl
  · exact ⟨bell, fun z => pos_g hf z ▸ s.lit (h.noble_pos hf hv z),
      fun z => neg_g hf z ▸ s.lit (h.noble_neg hf hv z)⟩
  have e (q : ∀ i : Page t L, Score (Table.dry T i)) (hq : ∀ i, Bell (q i) 0) (z) :
      a.LitUp (fun i => (q i).ge z) := by
    simp only [fun i => (hq i).eq_zero, Score.zero_def, Score.ge_constant]
    split <;> [exact s.top; exact s.bot]
  exact ⟨bell,e _ bell,e _ (fun i => (bell i).neg)⟩

end Border

variable [Nontrivial R] (g : b.Auto)

def view (i) := (h.dry i).room g

section
variable (X)

abbrev send (a u m) := X.row ((b.pen a u m).shear * g)

abbrev cold := X.fixed (peg b g .z (-1))

abbrev hot := X.fixed (peg b g .u 1)

end

include h

lemma send_g (a u m z) :
    (send X g a u m z).g = fun i => ((h.view g i).D a u m).pos.ge z :=
  funext fun i => congrArg (fun y => y.ge z) ((h.dry i).live.pos g a u m)

lemma cold_g (a u m z) :
    (cold X g z).g = fun i => ((h.view g i).D a u m).neg.ge z :=
  funext fun i => congrArg (fun y => y.ge z) ((h.dry i).live.neg g a u m)

lemma bell_D (a u m i) : Bell ((h.view g i).D a u m).pos 1 :=
  (h.dry i).live.bell g a u m

lemma col_g (z) :
    (X.col g z).g = fun i => (h.view g i).F.pos.ge z :=
  funext fun i => congrArg (fun y => y.ge z) ((h.dry i).F g).symm

lemma hot_g (z) :
    (hot X g z).g = fun i => (h.view g i).F.neg.ge z :=
  funext fun i => congrArg (fun y => y.ge z)
    (((h.dry i).axis g .u).pos.trans ((h.dry i).sound g).F_pole.symm)

lemma bell_F (i) : Bell (h.view g i).F.pos 1 := by
  rw [view, (h.dry i).F]
  exact (X.d i).bell ((h.dry i).live.col g)

lemma send_l (a u m z i s n) :
    (send X g a u m z).l i s n = (((h.wet i s).live n).heard g a u m).pos.ge z :=
  congrArg (fun y => y.ge z) (((h.wet i s).live n).pos g a u m)

lemma cold_l (a u m z i s n) :
    (cold X g z).l i s n = (((h.wet i s).live n).heard g a u m).neg.ge z :=
  congrArg (fun y => y.ge z) (((h.wet i s).live n).neg g a u m)

variable [Nonempty (Page t L)]

lemma cold_noble (z) : (cold X g z).Noble :=
  h.noble_neg (fun i => (h.dry i).axis g .z) zero_lt_one z

lemma hot_noble (z) : (hot X g z).Noble :=
  h.noble_pos (fun i => (h.dry i).axis g .u) zero_lt_one z

lemma posts (a u m z) : (send X g a u m z).Posts (cold X g (-z)) where
  mobile := h.row_mobile ..
  currents := h.currents ..
  moves := h.moves _ _
  period i s n := congrArg (fun y => y.ge z) ((h.wet i s).periodic _ n)
  noble := h.cold_noble ..
  dry i := by
    rw [h.send_g, h.cold_g g a u m]
    exact (h.bell_D ..).compl zero_lt_one _
  wet i s n := by
    rw [h.send_l, h.cold_l g a u m]
    exact (((h.wet i s).live n).bell ..).compl zero_lt_one _

lemma col_weak (z) : (X.col g z).Weak := by
  refine .inr ⟨h.col_mobile .., _, h.hot_noble g (-z), fun i => ?_⟩
  rw [h.col_g, h.hot_g]
  exact (h.bell_F ..).compl zero_lt_one _

variable {a : Atlas T (Table.dry (t:=t) T)} (sv : Letter.Service a)
include sv

lemma sharp (x u m) :
    Atlas.Ready a.Sharp (fun i => (h.view g i).D x u m) 1 :=
  ⟨h.bell_D g x u m, fun z => h.send_g g x u m z ▸ sv.sharp (h.posts g x u m z),
    fun z => h.cold_g g x u m z ▸ (sv.lit (h.cold_noble g z)).sharp⟩

lemma column :
    Atlas.Ready a.Weak (fun i => (h.view g i).F) 1 :=
  ⟨h.bell_F g, fun z => h.col_g g z ▸ sv.weak (h.col_weak g z),
    fun z => h.hot_g g z ▸ (sv.lit (h.hot_noble g z)).weak⟩

lemma wire (p n x m) :
    a.Wired p n (fun i => (h.view g i).D x (c p n) m) (fun i => (h.view g i).F) where
  compl z i := (h.bell_D ..).compl zero_lt_one z
  pos z y := by
    rw [← h.send_g, ← h.cold_g, ← h.col_g]
    refine sv.splits (h.posts ..) (h.col_weak ..) ?_
    rintro i s rfl
    rw [h.send_l, h.cold_l g x _ m]
    exact (((h.wet i s).live n).bell ..).splits zero_lt_one
      ((h.wet i s).respects_col g n x m y) z
  neg z y := by
    rw [← h.send_g, ← h.cold_g, ← h.hot_g]
    refine sv.splits (h.posts ..) (.inl (h.hot_noble ..)) ?_
    rintro i s rfl
    rw [h.send_l, h.cold_l g x _ m]
    exact (((h.wet i s).live n).bell ..).splits zero_lt_one
      (((h.wet i s).live n).respects_peg g x _ m y) z

lemma printed : a.Print c r (h.view g) :=
  ⟨fun i => (h.dry i).sound g, h.ready (fun i => (h.dry i).H g) sv,
    fun _ => h.ready (fun i => (h.dry i).X g _) sv, h.sharp g sv,
    h.column g sv, h.wire g sv⟩

lemma batch : a.Batch c r k := by
  refine ⟨_,h.printed 1 sv,fun i => ?_,fun v => ?_⟩
  · rw [view,(h.dry i).room_one]
    exact (h.dry i).session.seed
  · refine ⟨_,h.printed (b.keyLine v).shear sv,fun i => ?_⟩
    rw [view,(h.dry i).room_one]
    exact (h.dry i).snap v

end Precursor.Laws

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
