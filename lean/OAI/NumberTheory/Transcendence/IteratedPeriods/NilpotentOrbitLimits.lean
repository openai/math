module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.HomogeneousNilpotentOrbits
public import OAI.NumberTheory.Transcendence.IteratedPeriods.MonodromyBoundary
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDisc

import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.Groups.Root.Reflection
import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix

/-!
# Limit mixed Hodge structures for polarized nilpotent orbits

The relative weight splitting and the grading on the homogeneous flag
give opposition. For a two-parameter orbit, the second nilpotent satisfies
relative Lefschetz injectivity on the graded pieces of the first.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy

open MumfordTate.Spec OAI.LinearAlgebra

open Matrix
open scoped Matrix.Norms.Operator
attribute [local instance 100] LieRing.ofAssociativeRing
open Complex (I)

variable {n : Type} [Fintype n] [DecidableEq n]

open Groups

/-- An operator exists_grading the two flags in opposite ways on each
eigenspace of the weight splitting. -/
structure OpposedGrading {L : Mat n} (J : SplitMW L)
    (m : ℤ) (G : Filtration n) (D : Mat n) : Prop where
  anti : Antitone G
  top : ∃ p, G p = ⊤
  bot : ∃ p, G p = ⊥
  diagonal (a x) : x ∈ J.weightSpace a → D *ᵥ x ∈ J.weightSpace a
  left (a p x) : x ∈ J.weightSpace a → x ∈ G p → D *ᵥ x + (2*I*p) • x ∈ G (p+1)
  right (a q x) : x ∈ J.weightSpace a → x ∈ conjSub (G q) →
    D *ᵥ x + (2*I*↑(m+a-q)) • x ∈ conjSub (G (q+1))

namespace OpposedGrading

variable {L : Mat n} {J : SplitMW L} {m : ℤ} {G : Filtration n} {D : Mat n}
    (h : OpposedGrading J m G D)
variable {a p q : ℤ} {x : n → ℂ}

include h

lemma mem_of_weight_hodge_indices {S T : Submodule ℂ (n → ℂ)} (hs : ∀ v ∈ S, D *ᵥ v ∈ S)
    (d : ℤ)
    (hT : ∀ p q, d ≤ p + q → p + q = m + a →
      ∀ x ∈ S, x ∈ J.weightSpace a → x ∈ G p → x ∈ conjSub (G q) → x ∈ T) :
    ∀ p q, d ≤ p + q →
      ∀ x ∈ S, x ∈ J.weightSpace a → x ∈ G p → x ∈ conjSub (G q) → x ∈ T := by
  obtain ⟨b,hb⟩ := h.bot
  intro p q
  obtain ⟨k,hk⟩ := exists_nat_gt (2*b - (p+q))
  induction k generalizing p q with
  | zero =>
    intro _ x _ _ hx hy
    rcases le_or_gt b p with le | lt
    · exact (h.anti le |>.trans (hb.le.trans bot_le)) hx
    · exact (conjSub.monotone (h.anti (show b ≤ q by omega))
        |>.trans (by rw [hb, map_bot]; exact bot_le)) hy
  | succ k ih =>
    intro hd x hx he hf hg
    by_cases eq : p + q = m + a
    · exact hT p q hd eq x hx he hf hg
    let U := S ⊓ J.weightSpace a ⊓ G p ⊓ conjSub (G q)
    have hu : x ∈ U := ⟨⟨⟨hx, he⟩, hf⟩, hg⟩
    have left := h.left _ _ _ he hf
    have right := h.right _ _ _ he hg
    have dx : D *ᵥ x ∈ U :=
      ⟨⟨⟨hs _ hx, h.diagonal _ _ he⟩,
        ((G p).add_mem_iff_left ((G p).smul_mem _ hf)).mp (h.anti (by omega) left)⟩,
        ((conjSub (G q)).add_mem_iff_left ((conjSub (G q)).smul_mem _ hg)).mp
          (conjSub.monotone (h.anti (by omega)) right)⟩
    have hy := add_mem dx (U.smul_mem (2*I*p) hu)
    have hz := add_mem dx (U.smul_mem (2*I*↑(m+a-q)) hu)
    have := sub_mem
      (ih (p+1) q (by omega) (by omega) _ hy.1.1.1 hy.1.1.2 left hy.2)
      (ih p (q+1) (by omega) (by omega) _ hz.1.1.1 hz.1.1.2 hz.1.2 right)
    rw [add_sub_add_left_eq_sub, ← sub_smul, ← mul_sub] at this
    refine (T.smul_mem_iff ?_).mp this
    exact mul_ne_zero (by simp)
      (sub_ne_zero.mpr (by exact_mod_cast show p ≠ m+a-q by omega))

lemma mem_of_weight_hodge_indices_all {S T : Submodule ℂ (n → ℂ)} (hs : ∀ v ∈ S, D *ᵥ v ∈ S)
    (hT : ∀ p q, p + q = m + a →
      ∀ x ∈ S, x ∈ J.weightSpace a → x ∈ G p → x ∈ conjSub (G q) → x ∈ T)
    (hx : x ∈ S) (he : x ∈ J.weightSpace a) : x ∈ T := by
  obtain ⟨p,hp⟩ := h.top
  exact h.mem_of_weight_hodge_indices hs (p+p) (fun p q _ => hT p q) p p le_rfl x hx he
    (hp.ge Submodule.mem_top) (hp.ge Submodule.mem_top)

lemma eq_zero_of_lt (lt : m + a < p + q)
    (he : x ∈ J.weightSpace a) (hf : x ∈ G p) (hg : x ∈ conjSub (G q)) : x = 0 :=
  h.mem_of_weight_hodge_indices (S := ⊤) (T := ⊥) (fun _ _ => Submodule.mem_top) _
    (fun _ _ le eq => by omega) _ _ le_rfl x Submodule.mem_top he hf hg

lemma grading_on_piece (eq : p + q = m + a)
    (he : x ∈ J.weightSpace a) (hf : x ∈ G p) (hg : x ∈ conjSub (G q)) :
    D *ᵥ x = -(2*I*p) • x := by
  rw [neg_smul, ← add_eq_zero_iff_eq_neg]
  have hr := h.right _ _ _ he hg
  rw [show m+a-q = p by omega] at hr
  exact h.eq_zero_of_lt (by omega)
    (add_mem (h.diagonal _ _ he) ((J.weightSpace a).smul_mem _ he))
    (h.left _ _ _ he hf) hr

lemma comm {N : Mat n} (hl : Lowers N G) (hr : entrywiseConj N = N)
    (hc : ⁅J.Y, N⁆ = (-2:ℂ) • N) : ⁅D, N⁆ = (2*I) • N := by
  rw [← sub_eq_zero]
  apply J.ext_mulVec_weightSpace
  intro a x he
  rw [zero_mulVec]
  change x ∈ LinearMap.ker (⁅D, N⁆ - (2*I) • N).mulVecLin
  refine h.mem_of_weight_hodge_indices_all (S := ⊤) (fun _ _ => Submodule.mem_top) ?_ Submodule.mem_top he
  intro p q eq y _ hy hf hg
  have ny := h.grading_on_piece (q := q-1) (by omega) (J.lowers_weightSpace hc hy) (hl p y hf)
    (by rw [mem_conjSub, star_mulVec_eq_entrywiseConj, hr]; exact hl q _ hg)
  change (⁅D, N⁆ - (2*I) • N) *ᵥ y = 0
  rw [Ring.lie_def, sub_mulVec, sub_mulVec, smul_mulVec, ← mulVec_mulVec,
    ny, ← mulVec_mulVec, h.grading_on_piece eq hy hf hg, mulVec_smul]
  push_cast
  module

variable {F : Filtration n}

lemma opposed (cf : J.AssociatedGradedFlag F G)
    (cg : J.AssociatedGradedFlag (fun p => conjSub (F p)) (fun p => conjSub (G p)))
    (anti : Antitone F) (bot : ∃ p, F p = ⊥) (top : ∃ p, F p = ⊤) :
    IsOpposed (fun j => mw L (j - m)) F (fun p => conjSub (F p)) where
  monoW _ _ le := mw_mono L (sub_le_sub le le_rfl)
  antiF := anti
  antiG _ _ le := conjSub.monotone (anti le)
  botW := by obtain ⟨a,ha⟩ := J.low; exact ⟨a+m, by simpa⟩
  topW := by obtain ⟨a,ha⟩ := J.high; exact ⟨a+m, by simpa⟩
  botF := bot
  topF := top
  botG := by obtain ⟨p,hp⟩ := bot; exact ⟨p, by rw [hp, map_bot]⟩
  topG := by obtain ⟨p,hp⟩ := top; exact ⟨p, by rw [hp, map_top]⟩
  disjoint j p q eq := by
    rw [show j-1-m = j-m-1 by omega]
    rintro x ⟨xf,xg⟩
    have hx : x ∈ mw L (j-m) := sup_le (mw_mono _ (sub_one_lt _).le) inf_le_left xf
    have hz := h.eq_zero_of_lt (by omega) (J.weightProjector_mem _ x) (cf.forward _ _ x xf) (cg.forward _ _ x xg)
    have := J.sub_weightProjector_mem hx
    rwa [hz, sub_zero] at this
  spanning j p q eq := by
    rw [show j-1-m = j-m-1 by omega]
    intro x hx
    rw [← sub_add_cancel x (J.weightProjector (j-m) *ᵥ x)]
    refine add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left (J.sub_weightProjector_mem hx)))
      (h.mem_of_weight_hodge_indices_all (S := ⊤) (fun _ _ => Submodule.mem_top) ?_
        Submodule.mem_top (J.weightProjector_mem (j-m) x))
    intro a b e y _ he hf hg
    rw [← (J.weightProjector_weightSpace he (j-m)).trans (ite_eq_left rfl)]
    rcases le_or_gt p a with le | lt
    · exact Submodule.mem_sup_left (cf.back _ _ _ (h.anti le hf))
    · rw [sup_right_comm]
      exact Submodule.mem_sup_left
        (cg.back _ q y (conjSub.monotone (h.anti (by omega)) hg))

end OpposedGrading

/-! ## Construct the exists_grading -/

open NormedSpace (exp)

namespace PolarizedNilpotentOrbit

lemma conjugate_grading_by_exp {L Y A : Mat n} (hn : IsNilpotent L)
    (hy : ⁅Y, L⁆ = (-2:ℂ) • L) (ha : ⁅L, A⁆ = Y) :
    (exp (I • L))⁻¹ * A * exp (I • L) = A - I • Y - L := by
  have agree {N : Mat n} (h : IsNilpotent N) : (nilExp N).val = exp N :=
    (nilExp_val_sum h).trans (Grid.exp_of_pow_zero ℚ (isNilpotent_iff_pow_card.mp h)).symm
  have e : ⁅L, Y⁆ = (2:ℂ) • L := by rw [← lie_skew, hy, neg_smul, neg_neg]
  have d : ⁅-(I • L), ⁅-(I • L), A⁆⁆ = (-2:ℂ) • L := by
    rw [neg_lie, neg_lie, lie_neg, smul_lie, smul_lie, ha, lie_smul, e,
      neg_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_smul]
  have hz : ⁅-(I • L), ⁅-(I • L), ⁅-(I • L), A⁆⁆⁆ = 0 := by
    rw [d, neg_lie, smul_lie, lie_smul, lie_self, smul_zero, smul_zero, neg_zero]
  have nil : IsNilpotent (-(I • L)) := (hn.smul I).neg
  have := Root.action_exp nil hz
  rw [Root.action, ← nilExp_neg, agree nil, agree nil.neg, neg_neg,
    Matrix.exp_neg, d, neg_lie, smul_lie, ha] at this
  rw [this]; module

lemma exists_grading {L : Mat n} (J : SplitMW L)
    {B : Pairing n} {m : ℤ} {G : Filtration n}
    (hp : Antipodal B m (push (exp (I • L)) G))
    (hn : IsNilpotent L)
    (hy : ⁅J.Y, L⁆ = (-2:ℂ) • L)
    (hb : ⁅L, B.A (push (exp (I • L)) G)⁆ = J.Y)
    (realL : entrywiseConj L = L) (realY : entrywiseConj J.Y = J.Y) :
    ∃ X : Mat n,
      (∀ p x, x ∈ G p → X *ᵥ x + (2*I*p) • x ∈ G (p+1)) ∧
      entrywiseConj X = X + (2*I) • J.Y + (2*I*m) • (1 : Mat n) := by
  refine ⟨(exp (I • L))⁻¹ * B.A (push (exp (I • L)) G) * exp (I • L), ?_, ?_⟩
  · intro p x hx
    have u := Matrix.isUnit_exp (I • L)
    have h := (mem_push_iff u).mp (hp.1.grading_add_smul_mem (mulVec_mem_push _ hx))
    rw [mulVec_add, mulVec_smul, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      mat_inv_mul u, one_mulVec] at h
    exact h
  · rw [conjugate_grading_by_exp hn hy hb, map_sub, map_sub, hp.conj_grading, entrywiseConj_smul, realL, realY,
      Complex.star_def, Complex.conj_I]
    module

variable {r : Type} [Fintype r] {B : Pairing n} {m : ℤ} {N : r → Mat n}
    {F : Filtration n} {c : ℝ}

private theorem exists_opposed_grading (hc : RayControl) (h : PolarizedNilpotentOrbit B m N F c) :
    IsOpposed (fun j => mw (∑ i, N i) (j-m)) F (fun q => conjSub (F q)) ∧
    ∃ (J : SplitMW (∑ i, N i)), ∃ G D,
      OpposedGrading J m G D ∧ PolarizedNilpotentOrbit B m N G 0 ∧
      ∀ i, ⁅J.Y, N i⁆ = (-2:ℂ) • N i := by
  obtain ⟨J,G,realY,hy,hi,cf,hg,hb⟩ := h.exists_homogeneous_model hc
  have hp := hg.pure 1 (fun _ => zero_lt_one)
  rw [shift, pencil_imVec, lin_one] at hb hp
  obtain ⟨X,left,e⟩ := exists_grading J hp h.isNilpotent_sum hy hb (entrywiseConj_eq_of_rational h.isRationalPoint_sum) realY
  have cg := cf.conj realY (fun _ => (defined_mw h.isRationalPoint_sum _).conjSub_eq)
  suffices hd : OpposedGrading J m G (J.degreeZeroPart X) from
    ⟨hd.opposed cf cg h.anti h.bot h.top, J, G, _, hd, hg, hi⟩
  refine ⟨hg.anti, hg.top, hg.bot, ?_, ?_, ?_⟩
  · intro a x he
    rw [J.degreeZeroPart_weightSpace _ he]
    exact J.weightProjector_mem _ _
  · intro a p x he hx
    have := cf.weightProjector_mem (left p x hx) a
    rw [mulVec_add, mulVec_smul, J.weightProjector_weightSpace he a, ite_eq_left rfl] at this
    rwa [J.degreeZeroPart_weightSpace _ he]
  · intro a q x he hx
    have z : X *ᵥ x + (2*I*↑(m+a-q)) • x ∈ conjSub (G (q+1)) := by
      rw [mem_conjSub, star_add, star_mulVec_eq_entrywiseConj, e, star_smul, add_mulVec, add_mulVec,
        smul_mulVec, J.mem_weightSpace.mp (J.star_mem_weightSpace realY he), smul_mulVec, one_mulVec,
        smul_smul, add_assoc, add_assoc, ← add_smul, ← add_smul]
      convert left q (star x) hx using 3
      simp; ring
    have := cg.weightProjector_mem z a
    rw [mulVec_add, mulVec_smul, J.weightProjector_weightSpace he a, ite_eq_left rfl] at this
    rw [J.degreeZeroPart_weightSpace _ he]
    exact this

lemma mhs (hc : RayControl) (h : PolarizedNilpotentOrbit B m N F c) :
    ∃ M : MHS n, M.F = F ∧ M.W = fun j => mw (∑ i, N i) (j-m) :=
  ⟨⟨_, _, fun _ => defined_mw h.isRationalPoint_sum _, (exists_opposed_grading hc h).1⟩, rfl, rfl⟩

end PolarizedNilpotentOrbit

/-! ## One-parameter API -/

abbrev SingleOrbit (B : Pairing n) (m : ℤ) (N : Mat n) (F : Fil n) (c : ℝ) :=
  PolarizedNilpotentOrbit B m (fun _ : Unit => N) F c

namespace SingleOrbit

variable {B : Pairing n} {m : ℤ} {N : Mat n} {F : Fil n} {c : ℝ}

lemma shift_eq (y : Unit → ℝ) :
    shift (fun _ => N) (imVec y) = exp ((↑(y ()) * I) • N) := by
  rw [mul_comm]; simp [shift, pencil, imVec]

lemma of (nil : IsNilpotent N) (skew : B.Skew N) (rat : IsRationalPoint ℚ N)
    (low : Lowers N F)
    (hp : ∀ y : ℝ, c < y → Antipodal B m (push (exp ((↑y * I) • N)) F)) :
    SingleOrbit B m N F c where
  nil _ := nil
  skew _ := skew
  comm _ _ := Commute.refl _
  rat _ := rat
  lowers _ := low
  pure y hy := by rw [shift_eq]; exact hp _ (hy ())

lemma mhs (h : SingleOrbit B m N F c) (hc : RayControl) :
    ∃ M : MHS n, M.F = F ∧ M.W = fun j => mw N (j-m) := by
  simpa using PolarizedNilpotentOrbit.mhs hc h

open Filter Asymptotics

lemma criterion (h : SingleOrbit B m N F c) (a : ℤ) (x : n → ℂ) :
    x ∈ mw N a ↔
      (fun y : ℝ => B.lengthSq (push (exp ((↑y * I) • N)) F) x)
        =O[atTop] fun y => y ^ a := by
  obtain ⟨f,o,e⟩ := h.orbit
  simpa only [lin_one, Fintype.sum_unique, Real.rpow_intCast, Orbit.H, Orbit.ray,
    Fr.fil_atY, shift_eq, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, e,
    Pairing.lengthSq, isBigO_norm_left] using
    (o.single (u := 1) (fun _ => zero_lt_one)).criterion a x

end SingleOrbit

/-! ## The relative Lefschetz injection

Two parameters. Weights for the first-face nilpotent (`W`) and
for the total nilpotent (`M`), both centered at `m`.
-/

abbrev DoubleOrbit (B : Pairing n) (m : ℤ) (A N : Mat n) (G : Fil n) (c : ℝ) :=
  PolarizedNilpotentOrbit B m (fun b : Bool => if b then N else A) G c

namespace DoubleOrbit

variable {A N : Mat n}

lemma shift_eq (hc : Commute A N) (y : Bool → ℝ) :
    shift (fun b => if b then N else A) (imVec y) =
      exp ((↑(y false) * I) • A) * exp ((↑(y true) * I) • N) := by
  rw [← Matrix.exp_add_of_commute _ _ ((hc.smul_left _).smul_right _)]
  simp [shift, pencil, imVec, mul_comm I, add_comm]

variable {B : Pairing n} {m : ℤ} {G : Fil n} {c : ℝ}

lemma of
    (nilA : IsNilpotent A) (nilN : IsNilpotent N)
    (skewA : B.Skew A) (skewN : B.Skew N)
    (ratA : IsRationalPoint ℚ A) (ratN : IsRationalPoint ℚ N)
    (comm : Commute A N) (lowA : Lowers A G) (lowN : Lowers N G)
    (hp : ∀ s t : ℝ, c < s → c < t →
      Antipodal B m (push (exp ((↑s * I) • A)) (push (exp ((↑t * I) • N)) G))) :
    DoubleOrbit B m A N G c where
  nil := by rintro (_|_); exact nilA; exact nilN
  skew := by rintro (_|_); exact skewA; exact skewN
  comm := by
    rintro (_|_) (_|_)
    · exact Commute.refl _
    · exact comm
    · exact comm.symm
    · exact Commute.refl _
  rat := by rintro (_|_); exact ratA; exact ratN
  lowers := by rintro (_|_); exact lowA; exact lowN
  pure y hy := by rw [shift_eq comm, push_mul]; exact hp _ _ (hy _) (hy _)

section

variable (h : DoubleOrbit B m A N G 0)

include h

lemma face : SingleOrbit B m A (push (exp (I • N)) G) 0 := by
  have cc : Commute A N := h.comm false true
  refine SingleOrbit.of (h.nil false) (h.skew false) (h.rat false)
    ((h.lowers false).push_of_commute (cc.smul_right I).exp_right) ?_
  intro y hy
  have := h.pure (fun b => if b then 1 else y)
    (by rintro (_|_); exact hy; exact zero_lt_one)
  rw [shift_eq cc, push_mul] at this
  simpa using this

omit h in
lemma exp_span (nil : IsNilpotent N) {S : Submodule ℂ (n → ℂ)} {x : n → ℂ}
    (hx : ∀ k : ℕ, N ^ k *ᵥ x ∈ S) (z : ℂ) :
    exp (z • N) *ᵥ x ∈ S := by
  obtain ⟨k,hk⟩ := nil.smul z
  rw [Grid.exp_of_pow_zero ℂ hk, sum_mulVec]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [smul_pow, smul_mulVec, smul_mulVec]
  exact S.smul_mem _ (S.smul_mem _ (hx i))

lemma mem_lower_weight_of_nilpotent_pow_mem (hc : RayControl)
    {i : ℕ} {j p q : ℤ} (eq : p + q = j + i) {x : n → ℂ}
    (hw : x ∈ mw A (j-m)) (hf : x ∈ G p) (hg : x ∈ conjSub (G q))
    (hn : N ^ i *ᵥ x ∈ mw A (j-1-m)) :
    x ∈ mw A (j-1-m) := by
  obtain ⟨M,hF,hW⟩ := h.face.mhs hc
  have dis := M.opposed.disjoint j (p-i+1) q (by omega)
  rw [hF,hW] at dis
  have cc : Commute N A := h.comm true false
  have plus : Commute (exp (I • N)) A := ((cc.symm.smul_right I).exp_right).symm
  have minus : Commute (exp (-(I • N))) A := ((cc.symm.smul_right I).neg_right.exp_right).symm
  rw [← one_mulVec x, ← mat_mul_inv (Matrix.isUnit_exp (I • N)), ← Matrix.exp_neg,
    ← mulVec_mulVec]
  refine mw_commute plus (dis ⟨?_, Submodule.mem_sup_right ⟨mw_commute minus hw, ?_⟩⟩)
  · rw [show -(I • N) = I • N + (-2*I) • N by module,
      Matrix.exp_add_of_commute _ _ (((Commute.refl N).smul_left _).smul_right _),
      ← mulVec_mulVec]
    apply Submodule.mem_comap (f := (exp (I • N)).mulVecLin) |>.mp
    apply exp_span (h.nil true)
    intro k
    rw [Submodule.mem_comap, mulVecLin_apply]
    rcases le_or_gt i k with le | lt
    · rw [← Nat.sub_add_cancel le, pow_add, ← mulVec_mulVec]
      exact Submodule.mem_sup_left (mw_commute plus (mw_commute (cc.pow_left _) hn))
    · have step (s : ℕ) : N ^ s *ᵥ x ∈ G (p-s) := by
        induction s with
        | zero => simpa
        | succ s ih =>
          rw [pow_succ', ← mulVec_mulVec, Nat.cast_succ, ← sub_sub]
          exact h.lowers true _ _ ih
      exact Submodule.mem_sup_right ⟨mw_commute plus (mw_commute (cc.pow_left _) hw),
        mulVec_mem_push _ (h.anti (by omega) (step k))⟩
  · have real : entrywiseConj N = N := entrywiseConj_eq_of_rational (h.rat true)
    change star _ ∈ push _ _ _
    rw [star_mulVec_eq_entrywiseConj, entrywiseConj_exp, map_neg, entrywiseConj_smul, Complex.star_def,
      Complex.conj_I, real, neg_smul, neg_neg]
    exact mulVec_mem_push _ hg

omit h in
lemma stable_preimage {D : Mat n} {c : ℂ} (hc : ⁅D, N⁆ = c • N)
    {U : Submodule ℂ (n → ℂ)} (hU : ∀ x ∈ U, D *ᵥ x ∈ U)
    (i : ℕ) (x : n → ℂ) (hx : N ^ i *ᵥ x ∈ U) :
    N ^ i *ᵥ D *ᵥ x ∈ U := by
  induction i generalizing x with
  | zero =>
    rw [pow_zero, one_mulVec] at hx ⊢
    exact hU _ hx
  | succ i ih =>
    rw [pow_succ, ← mulVec_mulVec] at hx ⊢
    have e : N *ᵥ D *ᵥ x = D *ᵥ N *ᵥ x - c • (N *ᵥ x) := by
      rw [mulVec_mulVec, mulVec_mulVec, ← smul_mulVec, ← sub_mulVec,
        ← hc, Ring.lie_def, sub_sub_cancel]
    rw [e, mulVec_sub, mulVec_smul]
    exact sub_mem (ih _ hx) (U.smul_mem _ hx)

variable {L D : Mat n} {J : SplitMW L}

lemma isWeakRelativeFiltration (hc : RayControl) (hd : OpposedGrading J m G D)
    (ya : ⁅J.Y, A⁆ = (-2:ℂ) • A) (yn : ⁅J.Y, N⁆ = (-2:ℂ) • N) :
    IsWeakRelativeFiltration N (fun j => mw A (j-m)) (fun j => mw L (j-m)) where
  map_W _ := by rintro _ ⟨_,hx,rfl⟩; exact mw_commute (h.comm true false) hx
  map_M j := by
    rw [show j-2-m = j-m-2 by omega]
    rintro _ ⟨_,hx,rfl⟩
    exact J.lowers_mw yn hx
  inj j i x hx hn := by
    let U := mw A (j-m) ⊓ (mw A (j-1-m)).comap (N ^ i).mulVecLin
    have stable (x : n → ℂ) (hx : x ∈ U) : D *ᵥ x ∈ U := by
      have da := hd.comm (h.lowers false) (entrywiseConj_eq_of_rational (h.rat false)) ya
      have dn := hd.comm (h.lowers true) (entrywiseConj_eq_of_rational (h.rat true)) yn
      exact ⟨mw_stable da hx.1, stable_preimage dn (fun _ => mw_stable da) i x hx.2⟩
    have proj {j} {x} (hx : x ∈ mw A j) (a) : J.weightProjector a *ᵥ x ∈ mw A j :=
      J.weightProjector_preserves (fun _ => mw_stable ya) hx a
    have eq (k : ℕ) (a : ℤ) : N ^ k * J.weightProjector a = J.weightProjector (a - 2*k) * N ^ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show a - 2*(k.succ : ℤ) = a - 2*k - 2 by omega,
          pow_succ', mul_assoc, ih, ← mul_assoc, ← J.lowers_weightProjector yn, mul_assoc]
    have lead : J.weightProjector (j+i-m) *ᵥ x ∈ U := by
      refine ⟨proj hx.1 _, ?_⟩
      change N ^ i *ᵥ _ ∈ mw A _
      rw [mulVec_mulVec, eq, ← mulVec_mulVec]
      obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp hn
      rw [← e, mulVec_add, J.weightProjector_eq_zero_of_lt hv.2 (by omega), add_zero]
      exact proj hu.1 _
    have eq_zero_of_lt : J.weightProjector (j+i-m) *ᵥ x ∈ mw A (j-1-m) :=
      hd.mem_of_weight_hodge_indices_all stable (fun _ _ pq y hy _ hf hg =>
        h.mem_lower_weight_of_nilpotent_pow_mem hc (by omega) hy.1 hf hg hy.2) lead (J.weightProjector_mem _ _)
    rw [← add_sub_cancel (J.weightProjector (j+i-m) *ᵥ x) x]
    refine Submodule.add_mem_sup ⟨eq_zero_of_lt, J.weightSpace_le _ (J.weightProjector_mem _ _)⟩
      ⟨sub_mem hx.1 lead.1, ?_⟩
    dsimp only
    rw [show j+i-1-m = j+i-m-1 by omega]
    exact J.sub_weightProjector_mem hx.2

end

/-- The corner mixed Hodge structure, with relative Lefschetz injection
for the second nilpotent on the gradeds of the first weight filtration. -/
lemma corner (h : DoubleOrbit B m A N G c) (hc : RayControl) :
    ∃ M : MHS n, M.F = G ∧ M.W = (fun j => mw (A+N) (j-m)) ∧
      IsWeakRelativeFiltration N (fun j => mw A (j-m)) M.W := by
  obtain ⟨M,hF,hW⟩ := PolarizedNilpotentOrbit.mhs hc h
  refine ⟨M, hF, by simpa [add_comm] using hW, ?_⟩
  rw [hW]
  obtain ⟨J,_,_,d,g,e⟩ := (PolarizedNilpotentOrbit.exists_opposed_grading hc h).2
  exact isWeakRelativeFiltration g hc d (e false) (e true)

end DoubleOrbit

end OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy
