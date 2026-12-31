module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Fugue
public import OAI.NumberTheory.Langlands.LatticeModifications.Facet
public import OAI.NumberTheory.Langlands.DepthFlat

/-!
# Coherent diamond lifts

Produce a word tag in a book, independent of binary shape,
from any singleton tags through the prevailing fee.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Book

open CategoryTheory.Langlands

open scoped Ac
open Depths

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C]
  {α : Type} [DecidableEq α] (B : Book (FB C) α) (hv : ∀ a, B.Valid a)

omit [SemTensor C] [TailTensor C] in
lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.width_depress {A : FB C} {W h : ℝ} {x : Sb (win W A)}
    (hx : Killed h x.obj) :
    (tau (W-h) _).push ((tau (W-h) _).pull x) = x := by
  rw [Mor.push_pull, tau_range, ((len C).flat_win A W).D_eq (len_faithful C),
    sub_sub_cancel]
  exact inf_eq_left.mpr (killed_cut_iff.mp hx)

variable (W : ℝ)

def organ (hv : ∀ a, B.Valid a) :
    Glass.Fugue (fun d => Sb (win W (B.v d))) where
  play {d e f} _ x y := ((win W).map (B.mul d e f)).push (x.tensor y)
  braid {d e f} g x y := by
    rw [(hv f).braid g (by simp), AF.map_seq, Mor.seq_push]
    exact congrArg _ (Sb.braid_push_tensor x y)
  assoc {d e f a b c} g h j k x y z := by
    have t := congrArg (fun t => ((win W).map t).push ((x.tensor y).tensor z))
      ((hv c).assoc g h j k (by simp))
    simp only [AF.map_seq, Mor.seq_push] at t
    change ((win W).map (B.mul a f c)).push
        (((win W).map (B.mul d e a) ▷ₐ _).push _) =
      ((win W).map (B.mul d b c)).push
        ((_ ◁ₐ (win W).map (B.mul _ _ b)).push ((tAssoc ..).hom.push _)) at t
    rw [Sb.assoc_push_tensor, Sb.push_tensor, Mor.aid_push, Sb.push_tensor, Mor.aid_push] at t
    exact t

variable {B W}

/-- Tag combination at fee h; designed for nonempty words. -/
def keys (B : Book (FB C) α) (hv : ∀ a, B.Valid a) (h : ℝ)
    (x : ∀ i, Sb (win W (B.v {i}))) (a : Finset α) : Sb (win W (B.v a)) :=
  if ha : a.Nonempty then
    (tau (W-h) _).push ((B.organ W hv).merge (fun i => (tau (W-h) _).pull (x i)) ha)
  else ⊥

lemma keys_local (h : ℝ) {x y : ∀ i, Sb (win W (B.v {i}))} {a : Finset α}
    (e : ∀ i ∈ a, x i = y i) :
    B.keys hv h x a = B.keys hv h y a := by
  rw [keys, keys]
  split
  · refine congrArg _ (Glass.Fugue.localize _ _ _ _ ?_)
    intro i hi
    rw [e i hi]
  · rfl

variable {h : ℝ} (x : ∀ i, Sb (win W (B.v {i}))) {a b c : Finset α}

lemma keys_one (i) (hi : Killed h (x i).obj) :
    B.keys hv h x {i} = x i := by
  rw [keys, dite_eq_left (Finset.singleton_nonempty _), Glass.Fugue.first, width_depress hi]

variable (hp : 0 ≤ h) (hw : h ≤ W)
include hp hw

lemma keys_killed : Killed h (B.keys hv h x a).obj := by
  unfold keys
  split
  · refine killed_cut_tau hp (sub_nonneg.mpr hw) ?_
    rw [add_sub_cancel]
    exact (killed_win ..).sub _
  exact killed_cut_iff.mpr bot_le

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.facet_depress [StarTensor C] [WindowTensor C]
    {A B : FB C} (x : Sb (win W A)) (y : Sb (win W B)) :
    facet h ((tau (W-h) _).push x) ((tau (W-h) _).push y) =
      (tau (W-h) _).push (x.tensor y) := by
  simpa only [add_zero] using facet_fee (hp.trans hw) hp hw le_rfl le_rfl x y

lemma keys_pair [StarTensor C] [WindowTensor C]
    (ha : a.Nonempty) (hb : b.Nonempty) (g : CatWords a b c) :
    B.keys hv h x c =
      ((win W).map (B.mul a b c)).push (facet h (B.keys hv h x a) (B.keys hv h x b)) := by
  rw [keys, keys, keys, dite_eq_left (ha.mono g.left), dite_eq_left ha, dite_eq_left hb,
    Glass.Fugue.split _ _ g ha hb, facet_depress hp hw, ← Mor.seq_push, tau_nat, Mor.seq_push]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Book
