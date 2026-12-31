module

public import OAI.NumberTheory.Langlands.LatticeModifications.VolCross.Projective
public import OAI.NumberTheory.Langlands.AG.QC.BShort
import OAI.NumberTheory.Langlands.AG.BShortOps
import OAI.NumberTheory.Langlands.AG.Grass.Kernel
import OAI.NumberTheory.Langlands.AG.QC.DualIso
import OAI.NumberTheory.Langlands.AG.QC.Line.Eval

/-!
# Two simultaneous roots of z^(m+1)
-/

@[expose] public section
open Finset
namespace OAI.NumberTheory.Langlands.LatticeModifications.VolCross

variable {R S : Type*} [CommRing R] [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
  {x y : R} {m : ℕ}

def seg (n : ℕ) (x y : R) : R := ∑ i ∈ range n, x^i * y^(n-1-i)

lemma seg_mul : seg m x y * (x-y) = x^m - y^m := geom_sum₂_mul ..

lemma seg_step : seg (m+1) x y = x^m + y * seg m x y := geom_sum₂_succ_eq ..

lemma map_seg (f : F) : f (seg m x y) = seg m (f x) (f y) := by
  simp only [seg, map_sum, map_mul, map_pow]

structure Duet (m : ℕ) (x y : R) : Prop where
  left : x^(m+1) = 0
  rel : seg (m+1) y x = 0

namespace Duet

lemma right (h : Duet m x y) : y^(m+1) = 0 := by
  simpa only [h.rel, h.left, zero_mul, sub_zero] using
    (seg_mul (m := m+1) (x := y) (y := x)).symm

lemma resolve (h : Duet m x y) : y^m = -(x * seg m y x) := by
  rw [eq_neg_iff_add_eq_zero, ← seg_step]
  exact h.rel

lemma both (h : Duet m x y) : x^m * y^m = 0 := by
  rw [h.resolve, mul_neg, ← mul_assoc, ← pow_succ, h.left, zero_mul, neg_zero]

lemma reflect (f : F) (hi : Function.Injective f) (h : Duet m (f x) (f y)) :
    Duet m x y :=
  ⟨hi (by rw [map_pow, h.left, map_zero]), hi (by rw [map_seg, h.rel, map_zero])⟩

lemma send (f : F) (h : Duet m x y) : Duet m (f x) (f y) :=
  ⟨by rw [← map_pow, h.left, map_zero], by rw [← map_seg, h.rel, map_zero]⟩

lemma neg (h : Duet m x y) : Duet m (-x) (-y) := by
  rw [← neg_one_mul x, ← neg_one_mul y]
  refine ⟨by rw [mul_pow, h.left, mul_zero], ?_⟩
  calc
    _ = (-1)^m * seg (m+1) y x := by
      simp only [seg, Nat.add_sub_cancel, mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add,
        Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
    _ = _ := by rw [h.rel, mul_zero]

end Duet

open Polynomial

lemma root_only {n : ℕ} {p : Polynomial R} (h : (X - C x) * p = X^n) : x^n = 0 := by
  simpa using congrArg (evalRingHom x) h.symm

lemma root_duet {p : Polynomial R}
    (h : (X - C x) * ((X - C y) * p) = X^(m+1)) :
    Duet m x y := by
  refine ⟨root_only h, ?_⟩
  have e : seg (m+1) X (C x) = (X - C y) * p := by
    apply (monic_X_sub_C x).isRegular.left
    dsimp only
    rw [h, mul_comm, seg_mul, ← _root_.map_pow C, root_only h, map_zero, sub_zero]
  have t := congrArg (evalRingHom y) e
  rw [map_seg] at t
  simpa using t

end OAI.NumberTheory.Langlands.LatticeModifications.VolCross

end

/-! # Abstract projective moment -/

public section
open Finset
namespace OAI.NumberTheory.Langlands.LatticeModifications.VolCross

variable {R : Type*} [CommRing R]

lemma Duet.high {m n : ℕ} {x y : R} (h : Duet m x y) (hn : m < n) :
    seg n y x = 0 := by
  induction n, hn using Nat.le_induction with
  | base => exact h.rel
  | succ n hn ih =>
    rw [seg_step, ih, mul_zero, add_zero]
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, h.right, zero_mul]

private lemma chord' (z x : R) (j : ℕ) (reg : IsRegular (z+x)) :
    (z+x)^j = ∑ i ∈ range (j+2),
      x^(j+1-i) * (j+1).choose i * seg i z (-x) := by
  apply reg.right
  dsimp only
  rw [← pow_succ, ← sub_zero ((z+x) ^ _),
    show (0 : R) = (-x + x)^(j+1) from by simp, add_pow, add_pow,
    ← sum_sub_distrib, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc (_ * _) (seg ..), ← sub_neg_eq_add z x, seg_mul]
  ring

open Polynomial in
private lemma chord (z x : R) (j : ℕ) :
    (z+x)^j = ∑ i ∈ range (j+2),
      x^(j+1-i) * (j+1).choose i * seg i z (-x) := by
  have := congrArg (evalRingHom z) (chord' X (C x) j (monic_X_add_C x).isRegular)
  simp only [_root_.map_pow, _root_.map_add, map_sum, _root_.map_mul, map_natCast, map_seg,
    map_neg] at this
  simpa using this

variable [Algebra ℝ R] {S : Type*} [CommRing S] [Algebra ℝ S]
  {m : ℕ} {x : R} {h : S} {φ : R →ₐ[ℝ] S}
  {p : R →ₗ[ℝ] ℝ} {t : S →ₗ[ℝ] ℝ}

lemma moment (hm : 0 < m)
    (low : ∀ (a : R) (j : ℕ), j < m →
      t (φ a * h^j) = if j = m-1 then p a else 0)
    (root : Duet m (φ x) (φ x - h))
    (a : R) (u : ℕ) :
    t (φ a * h^(m-1+u)) = (m+u).choose u * p (a * x^u) := by
  -- Think of expanding h^(j+1) = (z+x)^(j+1)
  -- and dividing the difference at z and -x by z+x.
  let z := -(φ x - h)
  let s (i : ℕ) := seg i z (-(φ x))
  have expansion (a : R) (j : ℕ) :
      t (φ a * h^j) =
        ∑ i ∈ range (j+2), t (φ (a * (x^(j+1-i) * (j+1).choose i)) * s i) := by
    have e := chord z (φ x) j
    rw [show z + φ x = h by dsimp [z]; ring] at e
    rw [e, mul_sum, map_sum]
    exact sum_congr rfl fun i _ => by
      rw [map_mul φ, map_mul φ, map_pow, map_natCast, mul_assoc (φ a)]

  -- Triangularity solves for the push of s i through i = m.
  -- Higher terms already zero by the duet.
  have push (i : ℕ) (a : R) : t (φ a * s i) = if i = m then p a else 0 := by
    induction i using Nat.strong_induction_on generalizing a with
    | h i ih =>
      by_cases e : m < i
      · rw [ite_eq_right (Ne.symm e.ne), show s i = 0 from root.neg.high e, mul_zero, map_zero]
      cases i with
      | zero => simp [s, seg, hm.ne]
      | succ j =>
        have E := expansion a j
        rw [low a j (by omega), sum_eq_single_of_mem (j+1) (mem_range.mpr (by omega))] at E
        · simp only [show (j = m-1) = (j+1 = m) from propext (by omega)] at E
          simpa using E.symm
        · intro i hi ne
          rw [mem_range] at hi
          rw [ih i (by omega), ite_eq_right (by omega)]
  rw [expansion, sum_eq_single_of_mem m (mem_range.mpr (by omega))]
  · rw [push, ite_eq_left rfl, show m-1+u+1 = m+u by omega, Nat.add_sub_cancel_left,
      ← Nat.choose_symm_add, ← mul_assoc, mul_comm _ (_ : R),
      ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  · intros; rw [push, ite_eq_right ‹_›]

end OAI.NumberTheory.Langlands.LatticeModifications.VolCross

end

/-!
# Numerically trivial total Chern class

Characteristic polynomial test on full splittings, for top-degree
identities.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.VolCross
open AG Space Euler

variable {k : Type} [Field k] {X Y Z : Space k} {d : ℕ}

open QC Polynomial

def Peel (Q : QC X) (L : Line X) (E : QC X) : Prop :=
  (∃ (i : E ⟶ Q) (p : Q ⟶ L.sheaf), BShort i p) ∨
  (∃ (i : L.sheaf ⟶ Q) (p : Q ⟶ E), BShort i p)

def tint (L : Line X) : N X := -mark L.cls

/-- Successive line factors of Q. Polynomial has roots the Chern
classes of the duals of those factors (so roots for P = Q dual). -/
inductive Spectrum : QC X → Polynomial (N X) → Prop where
  | nil {Q} (h : Q.HasRank 0) : Spectrum Q 1
  | cons {Q L E p} (q : Peel Q L E) (h : Spectrum E p) :
      Spectrum Q ((.X - C (tint L)) * p)

/-- c(P) = 1 numerically by splitting principle. -/
def Blank (Q : QC X) (n : ℕ) : Prop :=
  ∀ ⦃T : Space k⦄ (f : T ⟶ X) {d} (ht : ProperDim T d) {p},
    Spectrum ((pull f).obj Q) p →
      ∀ j a, sage ht (a * ((p - Polynomial.X^n).coeff j)) = 0

variable {Q E : QC X} {L : Line X} {n : ℕ}

lemma see_tint (f : Y ⟶ X) (L : Line X) : see f (tint L) = tint (L.pull f) := by
  rw [tint, map_neg, see_mark, Pic.pull_cls]; rfl

lemma Peel.pull (h : Peel Q L E) (f : Y ⟶ X) :
    Peel ((pull f).obj Q) (L.pull f) ((pull f).obj E) := by
  rcases h with ⟨_, _, h⟩|⟨_, _, h⟩
  · exact .inl ⟨_, _, h.pull f⟩
  · exact .inr ⟨_, _, h.pull f⟩

lemma Spectrum.pull {p} (h : Spectrum Q p) (f : Y ⟶ X) :
    Spectrum ((pull f).obj Q) (p.map (see f).toRingHom) := by
  induction h with
  | nil h => rw [Polynomial.map_one]; exact .nil (h.pull f)
  | cons q _ ih =>
    rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, see_tint]
    exact .cons (q.pull f) ih

lemma Blank.pull (h : Blank Q n) (f : Y ⟶ X) : Blank ((pull f).obj Q) n :=
  fun _ g _ ht _ s => h (g ≫ f) ht s

lemma Blank.eq (h : Blank Q n) {p} (s : Spectrum Q p) : p = Polynomial.X^n := by
  apply sub_eq_zero.mp
  ext j
  rw [coeff_zero]
  refine detected fun f _ ht b => ?_
  have := h f ht (s.pull f) j b
  rw [← map_X (f := (see f).toRingHom), ← Polynomial.map_pow,
    ← Polynomial.map_sub, coeff_map] at this
  exact this

open Grass in
lemma taut_peel (h : Q.HasRank n) :
    ∃ D : QC (ProjB Q), D.HasRank (n-1) ∧
      Peel ((pull (π Q 1)).obj Q) (ProjB.O1 Q) D := by
  refine ⟨_, hasRank_K 1 h, Or.inl ⟨ι Q 1, q Q 1, ?_⟩⟩
  exact ⟨isBundle_K 1 h.isBundle, h.isBundle.pull _, (hasRank_Q ..).isBundle, fun x =>
    sePair_module_iff.mpr ⟨injective_ι x, exact_ι_q x, surjective_q _ _ x⟩⟩

variable [HigherAPI] [ProperAPI] [GLengthExact k]
variable [Grass.API] [PBPushAPI]

lemma split_inject (h : Q.HasRank n) :
    ∃ (T : Space k) (f : T ⟶ X), Function.Injective (see f) ∧
      ∃ p, Spectrum ((pull f).obj Q) p := by
  induction n generalizing X with
  | zero =>
    refine ⟨_, 𝟙 X, ?_, 1, .nil (h.pull _)⟩
    intro a b e
    rw [see_id, see_id] at e
    exact e
  | succ n ih =>
    obtain ⟨D, hr, s⟩ := taut_peel h
    obtain ⟨_, f, hi, p, t⟩ := ih hr
    refine ⟨_, f ≫ Grass.π Q 1, ?_, _, .cons (s.pull f) t⟩
    intro a b e
    rw [see_comp, see_comp] at e
    exact inj_proj h n.succ_pos (hi e)

lemma Blank.only {e} (h : Blank Q n) (l : Peel Q L E) (r : E.HasRank e) :
    tint L ^ n = 0 := by
  obtain ⟨_, f, i, _, s⟩ := split_inject r
  apply i
  rw [_root_.map_pow, see_tint, map_zero]
  exact root_only ((h.pull f).eq (.cons (l.pull f) s))

lemma Blank.duet {m e} {D : QC X} {K : Line X} (h : Blank Q (m+1))
    (l : Peel Q L E) (v : Peel E K D) (r : D.HasRank e) : Duet m (tint L) (tint K) := by
  obtain ⟨_, f, i, _, s⟩ := split_inject r
  apply Duet.reflect _ i
  rw [see_tint, see_tint]
  exact root_duet ((h.pull f).eq (.cons (l.pull f) (.cons (v.pull f) s)))

end OAI.NumberTheory.Langlands.LatticeModifications.VolCross

end
end

/-! # Tangent duet -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.VolCross
open AG Space Euler

variable {k : Type} [Field k] {X Y Z : Space k} {d : ℕ}

open QC

/-- The direction class and hyperplane fit the simultaneous-root pattern. -/
structure Timbre (m : ℕ) (E : QC X) (x : N X) : Prop where
  rank : E.HasRank m
  nil : x^(m+1) = 0
  duet : Duet m (see (Grass.π E 1) x) (see (Grass.π E 1) x - mark (ProjB.O1 E).cls)

variable {m : ℕ} {E F Q D : QC X} {L : Line X}

section Peel

private lemma bmid {i : D ⟶ E} {p : E ⟶ Q} (s : BShort i p) (g : E ≅ F) :
    BShort (i ≫ g.hom) (g.inv ≫ p) :=
  s.of_iso (.refl _) g (.refl _) (by simp) (by simp)

lemma Peel.mid (s : Peel E L D) (g : E ≅ F) : Peel F L D := by
  rcases s with ⟨_, _, s⟩|⟨_, _, s⟩
  · exact .inl ⟨_, _, bmid s g⟩
  · exact .inr ⟨_, _, bmid s g⟩

lemma Peel.dual (s : Peel E L D) (e : E.IsBundle) (d : D.IsBundle) :
    Peel (dual ⟨E, e⟩) L.dual (dual ⟨D, d⟩) := by
  rcases s with ⟨_, _, s⟩|⟨_, _, s⟩
  · exact .inr ⟨_, _, s.dual⟩
  · exact .inl ⟨_, _, s.dual⟩

lemma Peel.tensor (s : Peel E L D) (M : Line X) :
    Peel (M.sheaf.tensor E) (M.mul L) (M.sheaf.tensor D) := by
  rcases s with ⟨_, _, s⟩|⟨_, _, s⟩
  · exact .inl ⟨_, _, s.tensor_left M.isLine.isBundle⟩
  · exact .inr ⟨_, _, s.tensor_left M.isLine.isBundle⟩

end Peel

private lemma twist (M : Line X) (h : E.HasRank m) : (M.sheaf.tensor E).HasRank m := by
  simpa only [one_mul] using QC.HasRank.tensor M.isLine h

private lemma untwisted (L : Line X) (h : E.HasRank m) :
    let G := L.sheaf.tensor E
    let f := Grass.π G 1
    ∃ D : QC (ProjB G), D.HasRank (m-1) ∧
      Peel ((pull f).obj E) ((L.pull f).dual.mul (ProjB.O1 G)) D := by
  intro G f
  let M := L.pull f
  obtain ⟨D, r, s⟩ := taut_peel (twist L h)
  refine ⟨_, twist M.dual r, (s.tensor M.dual).mid ?_⟩
  exact (tensorAssoc _ M.sheaf ((pull f).obj E)).symm ≪≫
    tensorIso M.evalIso (.refl _) ≪≫ tensorLid _

variable [HigherAPI] [ProperAPI] [GLengthExact k]
variable [Grass.API] [PBPushAPI]

lemma Blank.east (h : Blank Q (m+1)) (l : Peel Q L E) (r : E.HasRank m) :
    Timbre m (L.dual.sheaf.tensor E) (tint L) := by
  refine ⟨twist _ r, h.only l r, ?_⟩
  let f := Grass.π (L.dual.sheaf.tensor E) 1
  obtain ⟨_, hr, s⟩ := untwisted L.dual r
  have g := (h.pull f).duet (l.pull f) s hr
  have e : ((L.dual.pull f).dual).cls = (L.pull f).cls := by
    rw [Line.cls_dual, ← Pic.pull_cls, Line.cls_dual, map_neg, neg_neg]; rfl
  unfold tint at g
  rw [Line.cls_mul, e, mark_add, neg_add] at g
  rw [see_tint, sub_eq_add_neg]
  exact g

lemma Blank.west (h : Blank Q (m+1)) {K : Bund X} (l : Peel Q L K.obj)
    (r : K.obj.HasRank m) :
    Timbre m (L.sheaf.tensor (dual K)) (-tint L) := by
  refine ⟨twist _ r.dual, ?_, ?_⟩
  · rw [← neg_one_mul, mul_pow, h.only l r, mul_zero]
  let f := Grass.π (L.sheaf.tensor (dual K)) 1
  obtain ⟨D, hr, s⟩ := untwisted L r.dual
  have u := (s.dual (r.dual.pull f).isBundle hr.isBundle).mid
    (bidualIso ((Bund.pull f).obj K)).symm
  have g := ((h.pull f).duet (l.pull f) u (HasRank.dual hr)).neg
  rw [map_neg, see_tint]
  simpa only [tint, neg_neg, Line.cls_dual, Line.cls_mul, mark_add, mark_neg,
    neg_add, sub_eq_add_neg] using g

end OAI.NumberTheory.Langlands.LatticeModifications.VolCross
