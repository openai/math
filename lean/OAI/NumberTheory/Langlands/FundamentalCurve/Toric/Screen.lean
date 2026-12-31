module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Bracket
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Lectern
import OAI.NumberTheory.Langlands.AbelSbBasic
import Mathlib.Tactic.Linarith

/-!
# The common interpolation calculation

Here and below the jet packet is the kernel of shortening by a linear
power. We need two settings: generically and on a local interval. Here is
the common input. The proof uses shortened widths on the same screen;
works literally in the limit category, without any induction on internal
width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open OC Filter AddMonoidAlgebra
open scoped Ac

variable {s : Scale} {R : Type} [CommRing R]

abbrev bin (s : Scale) (a : ℝ) := Wire.leaf (line s a)
abbrev pair (s : Scale) (a b : ℝ) := Wire.pair (bin s a) (bin s b)

structure Screen (s : Scale) (R : Type) [CommRing R] (C : Ac.{0}) [Abel C]
    extends Lectern s R C where
  tested : toLectern.Tested
  okLin (a b : ℝ) (p : R × R) (t : ℝ) : ok (linM s a b p t)
  okBr (a b c d : ℝ) (q : ℕ) {t : ℝ} : 0 ≤ t → ok (brM s a b c d q t)
  k : Type
  [field : Field k]
  residue : R →+* k
  onto (X Y : Wire s) {A : Mat X.space Y.space R} : ok A →
    (∀ᶠ i in s.U, (Mat.map A residue i).rank = Fintype.card (Y.space.basis i)) →
    (mp X Y A).range = ⊤
  lft (X Y : Wire s) : Sb (obj X) → Sb (obj (.pair X Y))
  rgt (X Y : Wire s) : Sb (obj Y) → Sb (obj (.pair X Y))
  ker_lft (X Y Z) {A} : ok A →
    (mp (.pair X Z) (.pair Y Z) (Mat.tensor A (Mat.id _))).ker =
    lft X Z (mp X Y A).ker
  ker_rgt (X Y Z) {A} : ok A →
    (mp (.pair X Y) (.pair X Z) (Mat.tensor (Mat.id _) A)).ker =
    rgt X Y (mp Y Z A).ker

namespace Screen

attribute [instance] field

variable {C : Ac} [Abel C] (P : Screen s R C)

def lab (X : Wire s) := (P.tests X P.tested).lab

lemma test (X Y : Wire s) {A} (h : P.ok A) :
    (P.lab X).Reflects A (P.mp X Y A).ker :=
  P.reflects X Y h P.tested

/-- Shortening by thickness `t`, with explicit width `b`. -/
def chop (a b : ℝ) (p : R × R) (t : ℝ) :
    Mor (P.obj (bin s a)) (P.obj (bin s b)) :=
  P.mp _ _ (linM s a b p t)

def jet (a : ℝ) (p : R × R) (t : ℝ) : Sb (P.obj (bin s a)) :=
  (P.chop a (a - max t 0) p (max t 0)).ker

variable {a b t : ℝ}

lemma ker_chop (p : R × R) (ht : 0 ≤ t) (he : a - t = b) :
    (P.chop a b p t).ker = P.jet a p t := by
  rw [jet, max_eq_left ht, he]

lemma bar_clamp (p q : R × R) (t : ℝ) : bar s p q (max t 0) = bar s p q t := by
  funext
  simp only [bar, wid_max_zero]

lemma jet_test (U : Sb (P.obj (bin s a))) (p : R × R) (t : ℝ) :
    U ≤ P.jet a p t ↔ (P.lab _).Sees U (seg s a) (bar s vars (pairMap cst p) t) := by
  rw [← bar_clamp]
  exact (P.test (bin s a) (bin s (a - max t 0)) (P.okLin ..)).test (lin_code p (le_max_right _ _) rfl)

lemma mono_jet (a : ℝ) (p : R × R) : Monotone (P.jet a p) :=
  fun _ _ h => (P.jet_test ..).mpr (((P.jet_test ..).mp le_rfl).mono_bar h)

private lemma residue_ne {p : R × R} (hp : irr p = ⊤) :
    pairMap P.residue p ≠ 0 := by
  intro h
  have e : irr (pairMap P.residue p) = ⊤ := by rw [← map_irr, hp, Ideal.map_top]
  simp [h, irr] at e

lemma chop_onto {p : R × R} (hp : irr p = ⊤) (ht : 0 ≤ t) (he : a - t = b) :
    (P.chop a b p t).range = ⊤ := by
  apply P.onto _ _ (P.okLin ..)
  rw [linM_map]
  exact linM_rank (P.residue_ne hp) ht he

lemma len_jet (a : ℝ) {p : R × R} (hp : irr p = ⊤) (t : ℝ) :
    P.len _ (P.jet a p t) = P.dur * min (max a 0) (max t 0) := by
  have h := P.push (P.chop a (a - max t 0) p (max t 0)) ⊤
  rw [Mor.push_top, P.chop_onto hp (le_max_right _ _) rfl, top_inf_eq,
    P.total, P.total, line_rank, line_rank] at h
  have e : min (max a 0) (max t 0) = max a 0 - max (a - max t 0) 0 := by grind
  rw [jet, e, mul_sub]
  exact eq_sub_of_add_eq' h

lemma len_jet_of_le {p : R × R} (hp : irr p = ⊤) (ht : 0 ≤ t) (hw : t ≤ a) :
    P.len _ (P.jet a p t) = P.dur * t := by
  rw [P.len_jet _ hp, max_eq_left ht, min_eq_right (hw.trans (le_max_left _ _))]

lemma disjoint_jet {p q : R × R} {u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hd : IsUnit (detB p q)) (he : t + u ≤ a) :
    P.jet a p t ⊓ P.jet a q u = ⊥ :=
  bot_unique <| Lab.Sees.transverse
    ((P.jet_test ..).mp inf_le_left) ((P.jet_test ..).mp inf_le_right) hd ht hu he

lemma contact {p q : R × R} {u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hp : irr p = ⊤) (hc : (P.lab (bin s a)).Silence (bar s p q u)) :
    P.jet a p t ≤ P.jet a q (t + u) :=
  (P.jet_test ..).mpr <| Lab.Sees.chain
    ((P.jet_test ..).mp le_rfl) hc.bar (irr_cst hp) ht hu

lemma test_push {M : Type} [AddCommMonoid M] (X Y Z : Wire s)
    {f g} {x : Box X.space M} {y : Box Y.space M} {z : Box Z.space M}
    {A : Mat X.space Y.space R} {B : Mat Y.space Z.space R} {U : Sb (P.obj X)}
    (oA : P.ok A) (hA : Codes x y A f) (oB : P.ok B) (hB : Codes y z B g) :
    (P.mp X Y A).push U ≤ (P.mp Y Z B).ker ↔ (P.lab X).Sees U x (fun i => g i * f i) := by
  rw [Mor.push_le_iff, ← Mor.ker_seq, ← P.seq X Y Z oA oB]
  exact (P.test X Z (P.admission.seq oA oB)).test (hA.seq hB)

lemma push_jet (p : R × R) {A : Mat (line s a) (line s b) R} {f}
    (oA : P.ok A) (hA : Codes (seg s a) (seg s b) A f) :
    (P.mp _ (bin s b) A).push (P.jet a p t) ≤ P.jet b p t :=
  (P.test_push (bin s a) (bin s b) (bin s (b - max t 0)) oA hA (P.okLin ..) (lin_code p (le_max_right t 0) rfl)).mpr <|
    ((P.jet_test ..).mp le_rfl).dvd (.of_forall fun _ => by
      rw [bar_clamp]
      exact dvd_mul_right ..)

lemma chop_other {p q : R × R} {u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hd : IsUnit (detB q p)) (he : u + t ≤ a) (hb : a - t = b) :
    (P.chop a b p t).push (P.jet a q u) = P.jet b q u := by
  apply P.eq_of_le (P.push_jet q (P.okLin ..) (lin_code p ht hb))
  have hd' : IsUnit (detB p q) := by
    rw [show detB p q = -detB q p by simp [detB, mul_comm]]
    exact hd.neg
  have hq := irr_top_of_det hd'
  rw [P.len_jet_of_le hq hu (by linarith)]
  have h := P.push (P.chop a b p t) (P.jet a q u)
  rw [P.ker_chop p ht hb, P.disjoint_jet hu ht hd he, P.bottom, add_zero,
    P.len_jet_of_le hq hu (by linarith)] at h
  exact h

/-- Length interpolation, in the non-overflow regime. -/
lemma interp {ι : Type} (p : ι → R × R) (r : ι → ℝ)
    (hp : ∀ i, irr (p i) = ⊤) (hr : ∀ i, 0 ≤ r i)
    (hd : Pairwise fun i j => IsUnit (detB (p i) (p j)))
    (s' : Finset ι) (he : ∑ i ∈ s', r i ≤ a) :
    P.len _ (s'.sup (fun i => P.jet a (p i) (r i))) = P.dur * ∑ i ∈ s', r i := by
  classical
  induction s' using Finset.induction_on generalizing a with
  | empty => simp [P.bottom]
  | @insert i s' hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    rw [Finset.sum_insert hi] at he
    let b := a - r i
    let f := P.chop a b (p i) (r i)
    have hk : P.jet a (p i) (r i) = f.ker := (P.ker_chop _ (hr i) rfl).symm
    have hs : ∑ j ∈ s', r j ≤ b := by dsimp [b]; linarith
    have hm (j) (hj : j ∈ s') :
        f.push (P.jet a (p j) (r j)) = P.jet b (p j) (r j) :=
      P.chop_other (hr i) (hr j) (hd (ne_of_mem_of_not_mem hj hi))
        (by
          have := Finset.single_le_sum (fun k _ => hr k) hj
          linarith) rfl
    have e : f.push (s'.sup (fun j => P.jet a (p j) (r j))) =
        s'.sup (fun j => P.jet b (p j) (r j)) := by
      apply le_antisymm
      · rw [Mor.push_le_iff]
        refine Finset.sup_le fun j hj => Mor.push_le_iff.mp ?_
        rw [hm j hj]
        exact Finset.le_sup (f := fun j => P.jet b (p j) (r j)) hj
      · refine Finset.sup_le fun j hj => ?_
        rw [← hm j hj]
        exact f.push_mono (Finset.le_sup (f := fun j => P.jet a (p j) (r j)) hj)
    have hi' : r i ≤ a := by
      have : 0 ≤ ∑ j ∈ s', r j := Finset.sum_nonneg fun j _ => hr j
      linarith
    rw [hk, ← P.push f, Mor.push_sup, Mor.push_ker, bot_sup_eq,
      inf_eq_right.mpr le_sup_left, e, ih hs, ← hk, P.len_jet_of_le (hp i) (hr i) hi',
      add_comm, mul_add]

lemma fill {ι : Type} [Fintype ι] (p : ι → R × R) (r : ι → ℝ)
    (hp : ∀ i, irr (p i) = ⊤) (hr : ∀ i, 0 ≤ r i)
    (hd : Pairwise fun i j => IsUnit (detB (p i) (p j)))
    (he : ∑ i, r i = a) :
    Finset.univ.sup (fun i => P.jet a (p i) (r i)) = ⊤ := by
  apply P.eq_of_le le_top
  rw [P.interp _ _ hp hr hd _ he.le, P.total, line_rank, he,
    max_eq_left (he ▸ Finset.sum_nonneg fun i _ => hr i)]

def chop₂ (a b c d : ℝ) (q : ℕ) (t : ℝ) :
    Mor (P.obj (pair s a b)) (P.obj (pair s c d)) :=
  P.mp _ _ (brM s a b c d q t)

/-- Graph-bracket packet. We only use at nonnegative depths. -/
def brace (a b : ℝ) (q : ℕ) (t : ℝ) : Sb (P.obj (pair s a b)) :=
  (P.chop₂ a b (a - t) (b - q * t) q t).ker

variable {q : ℕ} {c d t' : ℝ}

lemma ker_chop₂ (hc : a - t = c) (hd : b - q * t = d) :
    (P.chop₂ a b c d q t).ker = P.brace a b q t := by
  subst c d
  rfl

lemma chop₂_onto (ht : 0 ≤ t) (hc : a - t = c) (hd : b - q * t = d) :
    (P.chop₂ a b c d q t).range = ⊤ := by
  apply P.onto _ _ (P.okBr _ _ _ _ _ ht)
  rw [brM_map]
  exact brM_rank ht hc hd

lemma len_brace (ht : 0 ≤ t) :
    P.len _ (P.brace a b q t) =
    P.dur * ((plane s a b).rank - (plane s (a - t) (b - q * t)).rank) := by
  have h := P.len_range_ker (P.chop₂ a b (a - t) (b - q * t) q t)
  rw [P.chop₂_onto ht rfl rfl, P.total] at h
  rw [mul_sub]
  exact eq_sub_of_add_eq' h

variable {U : Sb (P.obj (pair s a b))}

lemma brace_test (ht : 0 ≤ t) :
    U ≤ P.brace a b q t ↔
      (P.lab _).Sees U (rect (seg s a) (seg s b)) (bar s leftV (rightV ^ q) t) :=
  (P.test (pair s a b) (pair s (a - t) (b - q * t)) (P.okBr _ _ _ _ _ ht)).test
    (br_code ht rfl rfl)

lemma diag_test (ht : 0 ≤ t) :
    U ≤ P.brace a b 1 t ↔
      (P.lab _).Sees U (rect (seg s a) (seg s b)) (bar s leftV rightV t) := by
  rw [P.brace_test ht, pow_one]

variable {p : R × R}

lemma lft_test (ht : 0 ≤ t) :
    U ≤ P.lft (bin s a) (bin s b) (P.jet a p t) ↔
      (P.lab _).Sees U (rect (seg s a) (seg s b)) (bar s leftV (pairMap cst p) t) := by
  rw [← P.ker_chop p ht rfl, chop, ← P.ker_lft _ _ _ (P.okLin ..)]
  refine (P.test (pair s a b) (pair s (a - t) b) ?_).test (lin_code_left p ht rfl)
  exact P.admission.tensor (P.okLin ..) (P.ok_id _)

lemma rgt_test (ht : 0 ≤ t) :
    U ≤ P.rgt (bin s a) (bin s b) (P.jet b p t) ↔
      (P.lab _).Sees U (rect (seg s a) (seg s b)) (bar s rightV (pairMap cst p) t) := by
  rw [← P.ker_chop p ht rfl, chop, ← P.ker_rgt _ _ _ (P.okLin ..)]
  refine (P.test (pair s a b) (pair s a (b - t)) ?_).test (lin_code_right p ht rfl)
  exact P.admission.tensor (P.ok_id _) (P.okLin ..)

lemma rect_diag (hp : irr p = ⊤) (ht : 0 ≤ t) (ht' : 0 ≤ t') (he : t + t' ≤ c) :
    P.lft (bin s a) (bin s b) (P.jet a p t) ⊓
    P.rgt (bin s a) (bin s b) (P.jet b p t') ≤ P.brace a b 1 c :=
  (P.diag_test ((add_nonneg ht ht').trans he)).mpr <|
    (Lab.Sees.chain ((P.lft_test ht).mp inf_le_left)
      ((P.rgt_test ht').mp inf_le_right).flip (irr_cst hp) ht ht').mono_bar he

lemma via_left (ht : 0 ≤ t) (ht' : 0 ≤ t') (he : t + t' < a) :
    P.brace a b 1 t ⊓ P.lft (bin s a) (bin s b) (P.jet a p t') ≤
    P.rgt (bin s a) (bin s b) (P.jet b p (t + t')) :=
  (P.rgt_test (add_nonneg ht ht')).mpr <|
    Lab.Sees.through ((P.diag_test ht).mp inf_le_left).flip ((P.lft_test ht').mp inf_le_right)
      ht ht' le_rfl (lin_code_right p (add_nonneg ht ht') rfl)
      ((Room.seg he (add_nonneg ht ht')).left _)

lemma via_right (ht : 0 ≤ t) (ht' : 0 ≤ t') (he : t + t' < b) :
    P.brace a b 1 t ⊓ P.rgt (bin s a) (bin s b) (P.jet b p t') ≤
    P.lft (bin s a) (bin s b) (P.jet a p (t + t')) :=
  (P.lft_test (add_nonneg ht ht')).mpr <|
    Lab.Sees.through ((P.diag_test ht).mp inf_le_left) ((P.rgt_test ht').mp inf_le_right)
      ht ht' le_rfl (lin_code_left p (add_nonneg ht ht') rfl)
      ((Room.seg he (add_nonneg ht ht')).right _)

lemma rect_frob {l : ℝ} (hq : q.Prime) (hp : irr (p ^ q) = ⊤)
    (ht : 0 ≤ t) (ht' : 0 ≤ t') (hl : 0 ≤ l) (he : t + (t' + l) ≤ c)
    (hz : (P.lab (pair s a b)).Silence (fun i => (q : R) ^ wid s i l)) :
    P.lft (bin s a) (bin s b) (P.jet a (p ^ q) t) ⊓
    P.rgt (bin s a) (bin s b) (P.jet b p (q * t')) ≤ P.brace a b q c := by
  have hn := add_nonneg ht' hl
  apply (P.brace_test ((add_nonneg ht hn).trans he)).mpr
  refine (Lab.Sees.chain ((P.lft_test ht).mp inf_le_left)
    ?_ (irr_cst hp) ht hn).mono_bar he
  rw [show (pairMap cst (p ^ q) : R[Two] × R[Two]) = pairMap cst p ^ q from
    Prod.ext (map_pow ..) (map_pow ..)]
  exact (((P.rgt_test (mul_nonneg (Nat.cast_nonneg _) ht')).mp inf_le_right).frob
    hq hz hl ht' le_rfl).flip


lemma chop_same (p : R × R) (ht : 0 ≤ t) (ht' : 0 ≤ t') (he : c ≤ t + t')
    (hb : a - t = b) :
    (P.chop a b p t).push (P.jet a p c) ≤ P.jet b p t' := by
  rw [← P.ker_chop p ht' rfl]
  apply (P.test_push (bin s a) (bin s b) (bin s (b - t')) (P.okLin ..)
    (lin_code p ht hb) (P.okLin ..) (lin_code p ht' rfl)).mpr
  refine (((P.jet_test ..).mp le_rfl).mono_bar he).dvd ?_
  filter_upwards [wid_add s ht ht'] with i h
  rw [bar, h, pow_add, mul_comm]
  exact dvd_refl _

section

variable {A : Mat (plane s a b) (plane s c d) R} {f}

lemma push_brace
    (oA : P.ok A)
    (hA : Codes (rect (seg s a) (seg s b)) (rect (seg s c) (seg s d)) A f)
    (ht : 0 ≤ t) :
    (P.mp (pair s a b) (pair s c d) A).push (P.brace a b q t) ≤ P.brace c d q t :=
  (P.test_push (pair s a b) (pair s c d) (pair s (c - t) (d - q * t))
    oA hA (P.okBr _ _ _ _ _ ht) (br_code ht rfl rfl)).mpr <|
    ((P.brace_test ht).mp le_rfl).dvd (.of_forall fun _ => dvd_mul_right ..)


lemma push_lft
    (oA : P.ok A)
    (hA : Codes (rect (seg s a) (seg s b)) (rect (seg s c) (seg s d)) A f)
    (ht : 0 ≤ t) :
    (P.mp (pair s a b) (pair s c d) A).push (P.lft _ _ (P.jet a p t)) ≤
      P.lft _ _ (P.jet c p t) := by
  rw [← P.ker_chop (a := c) p ht rfl, chop, ← P.ker_lft _ _ _ (P.okLin ..)]
  exact (P.test_push (pair s a b) (pair s c d) (pair s (c - t) d) oA hA
    (P.admission.tensor (P.okLin ..) (P.ok_id _)) (lin_code_left p ht rfl)).mpr <|
    ((P.lft_test ht).mp le_rfl).dvd (.of_forall fun _ => dvd_mul_right ..)

end

end Screen

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
