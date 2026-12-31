module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Reservation

/-!
# Billing both signs of the reservation
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align

open FundamentalCurve TopologicalSpace CompactlySupported Permission

variable {G : Ground} {w : Bay G}

namespace Bay

variable (w)
@[expose] public def pocket : Submodule ℝ w.Bill where
  carrier := {b | ∀ i : w.perm.Marker,
    (i.proj G.Pt b).val ∈ CcOn ((w.support i).val : Set _)}
  zero_mem' i := by rw [map_zero]; exact (CcOn _).zero_mem
  add_mem' {a b} ha hb i := by rw [map_add]; exact (CcOn _).add_mem (ha i) (hb i)
  smul_mem' c a ha i := by rw [map_smul]; exact (CcOn _).smul_mem c (ha i)

lemma pocket_incl (i : w.perm.Marker) (b) (h : ccSupportOn b ≤ w.support i) :
    i.incl G.Pt b ∈ w.pocket := by
  intro j
  by_cases e : i = j
  · subst j; rw [Marker.proj_incl]; exact h
  · rw [Marker.proj_incl_of_ne (Ne.symm e)]; exact (CcOn _).zero_mem

lemma pocket_unary {p} (h : ccSupport p ≤ w.C) (i : Fin 2) :
    w.unary i p ∈ w.pocket :=
  w.pocket_incl (.unary i) (ccFull G.Pt p) h

lemma pocket_graph (a : w.Disc) : w.graph a ∈ w.pocket :=
  w.pocket_incl (.graph PairIdx.two) (w.ink a)
    (show tsupport a.cc ⊆ w.S by rw [a.supp]; exact a.fits)

lemma nn_ink (a : w.Disc) : 0 ≤ w.ink a := a.nn

public lemma unary_mono (i : Fin 2) : Monotone (w.unary i) :=
  fun {a b} h => Marker.incl_mono (P := w.perm) (.unary i) G.Pt
    (show ccFull G.Pt a ≤ ccFull G.Pt b from h)

public lemma graph_mono : Monotone (w.perm.graph G.Pt PairIdx.two) :=
  Marker.incl_mono (P := w.perm) (.graph PairIdx.two) G.Pt

end Bay

lemma putNN {V W : Type} [AddCommMonoid V] [AddCommMonoid W]
    [Module ℝ V] [Module ℝ W] [PartialOrder V] [PartialOrder W]
    {l : V →ₗ[ℝ] W} (mono : Monotone l) {x} (h : 0 ≤ x) :
    0 ≤ l x := (map_zero l).symm.le.trans (mono h)

namespace Reservation

variable [ContinuousConstSMul G.Z G.Pt] {f : G.Z} {p : C_c(G.Pt, ℝ)} (R : Reservation w f p)

@[expose] public section

def part (b : w.Disc) := w.unary 1 (R.note (w.ink b))

def rebate (_ : Reservation w f p) : w.Bill :=
  w.unary 1 (G.turn f p) - w.unary 0 p

def due (b : w.Disc) (m : ℝ) :=
  w.graph b - R.part b + m • R.rebate

def wage : w.Bill :=
  w.unary 1 R.key +
  ((w.unary 0 p + w.unary 0 R.key) + (w.unary 1 (G.turn f p) + w.unary 1 R.key))

def error :=
  (w.graph R.reserve + R.part R.reserve) + R.wage

end

lemma pocket_part (b : w.Disc) : R.part b ∈ w.pocket :=
  w.pocket_unary (R.fits b) 1

omit [ContinuousConstSMul G.Z G.Pt] in
lemma pocket_sub {a b : w.Bill} (ha : a ∈ w.pocket) (hb : b ∈ w.pocket) :
    a-b ∈ w.pocket := by
  have e : a-b=a+(-1:ℝ) • b :=
    (sub_eq_add_neg a b).trans (congrArg (a + ·) (neg_one_smul ℝ b).symm)
  rw [e]
  exact w.pocket.add_mem ha (w.pocket.smul_mem _ hb)

lemma pocket_rebate : R.rebate ∈ w.pocket := by
  exact pocket_sub (w.pocket_unary R.turnFits 1) (w.pocket_unary R.paidFits 0)

public lemma pocket_due (b : w.Disc) (m : ℝ) : R.due b m ∈ w.pocket := by
  exact w.pocket.add_mem (pocket_sub (w.pocket_graph b) (R.pocket_part b))
    (w.pocket.smul_mem m R.pocket_rebate)

public lemma pocket_error : R.error ∈ w.pocket :=
  let k := w.pocket_unary (p := R.key) R.gap.right
  w.pocket.add_mem (w.pocket.add_mem (w.pocket_graph R.reserve) (R.pocket_part R.reserve))
    (w.pocket.add_mem (k 1) (w.pocket.add_mem
      (w.pocket.add_mem (w.pocket_unary R.paidFits 0) (k 0))
      (w.pocket.add_mem (w.pocket_unary R.turnFits 1) (k 1))))

public lemma error_nonneg : 0 ≤ R.error :=
  let k i := putNN (w.unary_mono i) R.gap.le
  let d := w.nn_ink R.reserve
  add_nonneg (add_nonneg (putNN w.graph_mono d) (putNN (w.unary_mono 1) (putNN R.mono d)))
    (add_nonneg (k 1) (add_nonneg
      (add_nonneg (putNN (w.unary_mono 0) R.paid) (k 0))
      (add_nonneg (putNN (w.unary_mono 1) (putNN (G.turn_mono f) R.paid)) (k 1))))

section

variable {A N D : Type}
  [AddCommGroup A] [Module ℝ A] [PartialOrder A] [IsOrderedAddMonoid A] [IsOrderedModule ℝ A]
  [AddCommGroup N] [Module ℝ N]
  [AddCommGroup D] [Module ℝ D] [PartialOrder D]
  (x y : N →ₗ[ℝ] A) (t : N →ₗ[ℝ] N) (g : D →ₗ[ℝ] A) (n : D →ₗ[ℝ] N)

public lemma both_bills (p k : N) (a b c r : D) (m : ℝ) {δ ε} (de : δ ≤ (ε:ℝ))
    (gm : Monotone g) (nm : Monotone (y.comp n))
    (h : b ≤ a + δ • r) (j : c ≤ b + δ • r) :
    let u := m • p - δ • p
    let v := -(m • p) - δ • p
    let e := δ • k
    let B := g b - y (n b) + m • (y (t p) - x p)
    let W := y k + ((x p + x k) + (y (t p) + y k))
    let E := (g r + y (n r)) + W
    0 ≤ E →
    B - ε • E ≤ y (-n c - e) + g a + (x (v - e) + y (t u - e)) ∧
    -B - ε • E ≤ y (n a - e) + -g c + (x (u - e) + y (t v - e)) := by
  intro u v e B W E nn
  have gh := gm h
  have gj := gm j
  have nh := nm h
  have nj := nm j
  simp only [map_add, map_smul, LinearMap.comp_apply] at gh gj nh nj
  constructor <;> refine (sub_le_sub_left (smul_le_smul_of_nonneg_right de nn) _).trans ?_
  case' left =>
    refine sub_nonneg.mp ((add_nonneg (sub_nonneg.mpr gh) (sub_nonneg.mpr nj)).trans_eq ?_)
  case' right =>
    refine sub_nonneg.mp ((add_nonneg (sub_nonneg.mpr nh) (sub_nonneg.mpr gj)).trans_eq ?_)
  all_goals
    simp only [u,v,e,B,E,W,map_neg,map_sub,map_smul,smul_add,smul_sub]
    abel

end

end Reservation
end OAI.NumberTheory.Langlands.HeckeLFunctions.Align
