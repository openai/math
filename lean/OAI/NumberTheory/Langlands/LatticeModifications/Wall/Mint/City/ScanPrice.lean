module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Dot
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.Append

/-! # Equal pricing of interval presentations -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

open Dormant

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  [Finite σ]
  {C : City.{u} S σ T} [C.Flourishes] {i j : C.Site}
  [GD.FloorAPI R.k] [ChartedAPI R.k]
  {b : Prop} (n : ℕ)

private lemma swap {A : Type*} [CommRing A] (x y z : A)
    (h : z * (x - y) = 0) (n : ℕ) :
    x^n - (x + z)^n = y^n - (y + z)^n := by
  have m (w : A) (a) (k : z * a = 0) (n : ℕ) :
      (w + z)^n * a = w^n * a := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc,ih,pow_succ']
      linear_combination w^n * k
  have g (n : ℕ) : z * (x^n - y^n) = 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ]
      linear_combination x * ih + y^n * h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,pow_succ,pow_succ]
    linear_combination (x+z) * ih - g n - m y (x-y) h n

private lemma cls_mul {k : Type} [Field k] {X : Space k} {G : GD X} (L M : ELine G) :
    EPicR.cls (L.mul M) = EPicR.cls L + EPicR.cls M := by simp [EPicR.cls]

lemma Dot.fair [StampAPI] (d : C.Dot b) : Fair (d.pane n) where
  iso e := by
    change _ • price _ _ (RealCoeff.of _) ^ n = _ • price _ _ (RealCoeff.of _) ^ n
    rw [ELine.cls_eq e]
  clip {s L M} c a b e := by
    change EPicR.cls L ∈ measured d.i d.z at a
    change EPicR.cls M ∈ measured d.i d.z at b
    let v := price d.i d.z
    change _ • v _ ^ n - _ • v (EPicR.cls (L.mul s.L)) ^ n =
      _ • v _ ^ n - _ • v (EPicR.cls (M.mul s.L)) ^ n
    rw [cls_mul,cls_mul,map_add,map_add,← smul_sub,← smul_sub]
    refine congrArg _ (swap (v (EPicR.cls L)) (v (EPicR.cls M)) (v (EPicR.cls s.L)) ?_ n)
    refine Battalion.append s c.seen _ ?_
    intro j f t h p
    unfold v
    rw [map_sub,f.read_price h a,f.read_price h b,
      EPicR.pull_cls,EPicR.pull_cls, sub_eq_zero]
    have m : ∀ ⦃A⦄ (x : t.space A), s.ideal.zeros.mem ((f.toSpace h).app x) := by
      intro A x
      change (s.ideal.pull _).val x = ⊥
      rw [p]; rfl
    let g := (f.toGD h).lift (f:=s.inc) (s.ideal.zeros.lift _ (fun x => m x)) rfl
    exact congrArg _ (congrArg RealCoeff.of (ELine.cls_eq ((EQC.pull g).mapIso e)))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
