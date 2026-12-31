module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Name
public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Reel.ReelPair
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.CategoryTheory.Langlands.ArrowRank
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-! # Filling from joint names -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Quill

open ArithmeticIntersections Arith Simulation
open scoped Ac

variable {R : Arith} {C : Ac.{0}} [Tensor C] {q : Quill R C}
  {E : Ac.{0}} [Tensor E] [Abel E] [Measured E] {i : TFun C E}
  {a b : q.D} {X Y : C}

abbrev region [Abel C] (q : Quill R C) (A : Set (Point R)) : Set (Size q.Name) :=
  Set.image (fun x => (q.truth x).size) A

theorem region_possible [Abel C] [Measured C] [TensorMeasured C] (q : Quill R C)
    (k : ∀ x : Point R, Compared (q.film x)) (A : Set (Point R)) :
    ∀ u ∈ q.region A, Possible q.ops u := by
  rintro _ ⟨x,_,rfl⟩
  exact ⟨_,_,_,_,inferInstance,_,q.truth x,k x,fun _ => rfl⟩

namespace Reel

open CategoryTheory.Langlands

variable {F : AF R.C E}

omit [Tensor E] in
theorem can_len (hy : F.RightExact) (f : Mor a b)
    {M} {p : Mor (q.U b) M} (hx : ExactA (q.U.map f) p) (he : p.Epic) :
    len E (Can (q.U.seq F) f) = len E (F M) := by
  have z := hy hx he
  change len E (F.map _).range.quot = _
  rw [z.1.range,← (len E).rk_eq_quot_ker,(len E).rk_epic z.2]

variable [Abel C] [TensorMeasured E] (r : Reel q.JT i (q.U.seq F))

theorem bass (hy : F.RightExact) (f : Mor a b) (x : q.Name X) (y : q.Name Y) :
    rk (r.cut f x) * len E (i Y) ≤
      rk (r.cut f (q.ops.both x y)) +
        len E (F (q.U (b ⊗ₒ x.A) ⊗ₒ q.ash y)) := by
  have c := R.rightExact_left (q.U (b ⊗ₒ x.A))
    (q.U.map y.f).exact_range (Sb.proj_epic _)
  let g := (q.U.seq F).map ((b ⊗ₒ x.A) ◁ₐ y.f)
  have cost : len E g.range.quot = len E (F (q.U (b ⊗ₒ x.A) ⊗ₒ q.ash y)) :=
    can_len hy _ c.1 c.2
  have size : (len E).rk (r.cylinder f x Y) = rk (r.cut f x) * len E (i Y) := by
    unfold cylinder
    rw [(len E).rk_epic_seq (r.turn ..).hom_epic,
      (len E).rk_seq_monic _ (tAssoc ..).hom_monic,rk_tensor_map,(len E).rk_aid]
    rfl
  have both : (len E).rk (g ≫ₐ r.cylinder f x Y) =
      rk (r.cut f (q.ops.both x y)) := by
    unfold cylinder g
    erw [← r.tandem,(len E).rk_epic_seq ((q.U.seq F).iso (tAssoc ..)).hom_epic,
      (len E).rk_seq_monic _ ((tLeft _).iso (i.mul ..)).inv_monic]
    rfl
  rw [← size,← both,← cost]
  apply le_of_add_le_add_left
  rw [add_left_comm, show (len E).rk g + len E g.range.quot = _ from
    (len E).sb_add_quot _]
  exact (len E).le_rk_seq_add _ _

theorem fills [Measured C]
    (hy : F.RightExact) (hi : Compared i) (k : ∀ x : Point R, Compared (q.film x))
    (A : Set (Point R)) (mass : ℝ) (pos : 0 ≤ mass)
    (up : ∀ M c, (∀ z ∈ A, z M ≤ c) → len E (F M) ≤ mass * c) (f : Mor a b) :
    Fills (r.bench f) (q.region A) := by
  intro X x ε he
  let B := q.U (b ⊗ₒ x.A)
  let t := R.rk B
  have ht : 0 ≤ t := R.rk_nonneg _
  let δ := ε / (mass * t + 1)
  have den : 0 < mass * t + 1 := by positivity
  have hd : 0 < δ := div_pos he den
  refine ⟨δ,hd,?_⟩
  intro Y y high
  have cap (z) (hz : z ∈ A) : z (B ⊗ₒ q.ash y) ≤ t * (δ * len C Y) := by
    rw [z.tensor,z.apply_bundle]
    refine mul_le_mul_of_nonneg_left ?_ ht
    have u : (1 - δ) * len C Y ≤ (q.truth z).size y := high _ ⟨z,hz,rfl⟩
    rw [true_size,(k z).size] at u
    linarith only [u]
  have cc : len E (F (B ⊗ₒ q.ash y)) ≤ ε * len C Y := by
    refine (up _ _ cap).trans ?_
    rw [← mul_assoc,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ ((len C).nonneg _)
    have e : δ * (mass * t + 1) = ε := div_mul_cancel₀ _ den.ne'
    linarith only [hd,e]
  rw [sub_mul, sub_le_iff_le_add]
  have e := r.bass hy f x y
  rw [hi.size] at e
  exact e.trans (add_le_add (le_refl _) cc)

end Reel
end OAI.NumberTheory.Langlands.FundamentalCurve.Quill
