module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Shift
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve
variable {R S : Type*} [CommRing R] [CommRing S]

open Polynomial

/-- Mathlib split-test polynomial. -/
def fork (D : WeierstrassCurve R) : R[X] :=
  C D.c₄ * X^2 + C (D.a₁ * D.c₄) * X -
    C (54*D.b₆ - 3*D.b₂*D.b₄ + D.a₂*D.c₄)

lemma fork_map (D : WeierstrassCurve R) (f : R →+* S) : (fork D).map f = fork (D.map f) := by
  simp [fork,map_ofNat]

def shear (a : R) : VariableChange R := ⟨1,0,a,0⟩
abbrev leanBy (E : WeierstrassCurve R) (a : R) := shear a • E

lemma map_leanBy (E : WeierstrassCurve R) (a) (f : R →+* S) :
    (leanBy E a).map f = leanBy (E.map f) (f a) := by
  unfold leanBy
  rw [← map_variableChange]
  congr 1
  ext <;> simp [VariableChange.map,shear]

section

open WeierstrassCurve
variable {F : Type*} [Field F] {E : WeierstrassCurve F}

variable {x y a b : F}

lemma Hinge.fork_splits (h : Hinge (move E x y)) (hc : E.c₄ ≠ 0) :
    (fork E).Splits ↔ ∃ a, Root (move E x y) a := by
  have hn : 54*E.b₆ - 3*E.b₂*E.b₄ + E.a₂*E.c₄ = (E.a₂+3*x)*E.c₄ := by
    linear_combination 3*h.numerator
  simp only [fork,hn,Root,move_a₁,move_a₂]
  constructor
  · intro hs
    obtain ⟨a,ha⟩ := hs.exists_eval_eq_zero (by
      rw [sub_eq_add_neg,← map_neg,degree_quadratic hc]
      decide)
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] at ha
    exact ⟨a,mul_left_cancel₀ hc (by linear_combination ha)⟩
  · rintro ⟨a,ha⟩
    rw [show E.a₂ + 3*x = a^2 + E.a₁*a by linear_combination -ha]
    convert! (Splits.C E.c₄).mul ((Splits.X_sub_C a).mul (Splits.X_sub_C (-a-E.a₁))) using 1
    simp only [map_add,map_mul,map_pow,map_sub,map_neg]
    ring

lemma Root.alt (ha : Root E a) (hb : Root E b) : a = b ∨ a = -b-E.a₁ := by
  unfold Root at ha hb
  rw [← sub_eq_zero, ← sub_eq_zero (a:=a) (b := -b-_), ← mul_eq_zero]
  linear_combination ha - hb

lemma Root.map_iff {K : Type*} [Field K] (f : F →+* K) :
    Root (E.map f) (f a) ↔ Root E a := by
  rw [Root,Root,map_a₁,map_a₂,← map_pow,← map_mul,← map_add,← map_sub]
  exact map_eq_zero f

lemma Root.exists [IsAlgClosed F] (E : WeierstrassCurve F) : ∃ a, Root E a := by
  obtain ⟨a,ha⟩ := (IsAlgClosed.splits
    (C 1 * X^2 + C E.a₁ * X + C (-E.a₂))).exists_eval_eq_zero
      (by rw [degree_quadratic one_ne_zero]; decide)
  exact ⟨a, by simpa [Root,sub_eq_add_neg] using ha⟩

lemma Hinge.double_iff (h : Hinge E) (ha : Root E a) :
    2*a+E.a₁ = 0 ↔ E.c₄ = 0 := by
  unfold Root at ha
  rw [h.c4, show E.a₁^2 + 4*E.a₂ = (2*a+E.a₁)^2 by linear_combination -4*ha]
  simp

structure Flat (E : WeierstrassCurve F) : Prop extends Hinge E where
  a₁ : E.a₁ = 0
  a₂ : E.a₂ = 0

lemma Flat.map {K : Type*} [Field K] (h : Flat E) (f : F →+* K) : Flat (E.map f) :=
  ⟨(Hinge.map_iff f).mpr h.toHinge,by simp [h.a₁],by simp [h.a₂]⟩

lemma Flat.no_torsion (h : Flat E) {P : Pt E} {n : ℕ} (hn : (n:F) ≠ 0)
    (hp : n • P = 0) : P = 0 :=
  h.toHinge.cusp (α := 0) (by simp [Root,h.a₂]) (by simp [h.a₁]) hn hp

lemma Hinge.flatten (h : Hinge E) (hc : E.c₄ = 0) (ha : Root E a) :
    Flat (leanBy E a) := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;>
    simp [leanBy,shear,variableChange_def,h.a₃,h.a₄,h.a₆]
  · rw [add_comm]; exact (h.double_iff ha).mpr hc
  · unfold Root at ha
    linear_combination -ha

end


open WeierstrassCurve
variable {q : Nat.Primes} (D : WeierstrassCurve (ZMod q.val))
  (K : Type*) [Field K] [CharP K q.val]

variable {D K}

private lemma root_fr {a : K} (ha : Root (island D K) a) :
    Root (island D K) (a^q.val) := by
  have h := (Root.map_iff (frobenius K q.val)).mpr ha
  rwa [Island.frob_ok] at h

lemma Hinge.can_flatten (h : Hinge D) (hc : D.c₄ = 0) :
    ∃ a, Flat (leanBy D a) := by
  let L := AlgebraicClosure (ZMod q.val)
  obtain ⟨a,ha⟩ := Root.exists (island D L)
  have hd := (((map_iff (surf q L)).mpr h).double_iff ha).mpr
    (by rw [map_c₄,hc,map_zero])
  have he : a^q.val = a := by
    rcases (root_fr ha).alt ha with he | he
    · exact he
    · linear_combination he - hd
  obtain ⟨a,rfl⟩ := (pow_fixed_iff L _).mp he
  exact ⟨a,h.flatten hc ((Root.map_iff _).mp ha)⟩

open scoped Classical in
def pitch (D : WeierstrassCurve (ZMod q.val)) : ℤ :=
  if ∃ a, Root D a then 1 else -1

lemma pitch_sq : pitch D * pitch D = 1 := by
  unfold pitch; split <;> norm_num

lemma Hinge.fr [IsAlgClosed K] (h : Hinge D) (hc : D.c₄ ≠ 0) (P : Pt (island D K)) :
    Island.fr D K P = ((q.val:ℤ) * pitch D) • P := by
  have hh := (map_iff (surf q K)).mpr h
  have hn (a) (ha : Root (island D K) a) : 2*a+(island D K).a₁ ≠ 0 :=
    (hh.double_iff ha).not.mpr (by rw [map_c₄]; exact (_root_.map_ne_zero _).mpr hc)
  by_cases hs : ∃ a, Root D a
  · rw [pitch, ite_eq_left hs, mul_one, natCast_zsmul]
    obtain ⟨a,ha⟩ := hs
    have ha' := (Root.map_iff (surf q K)).mpr ha
    exact hh.froben_split ha' (hn _ ha') _ (Island.frob_ok D K) (fun _ => rfl)
      ((pow_fixed_iff K _).mpr ⟨a,rfl⟩) P
  · rw [pitch, ite_eq_right hs, mul_neg_one,neg_smul,natCast_zsmul]
    obtain ⟨a,ha⟩ := Root.exists (island D K)
    rcases (root_fr ha).alt ha with he | he
    · obtain ⟨a,rfl⟩ := (pow_fixed_iff K _).mp he
      exact (hs ⟨a,(Root.map_iff (surf q K)).mp ha⟩).elim
    · exact hh.froben_nonsplit ha (hn _ ha) _ (Island.frob_ok D K) (fun _ => rfl) he P

end OAI.NumberTheory.RankCircuits.XL.Reef
