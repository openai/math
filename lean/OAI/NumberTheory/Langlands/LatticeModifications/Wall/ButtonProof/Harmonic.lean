module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof.Pulse
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Polar

/-! # Harmonically detected relations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof
open Tags _root_.OAI.NumberTheory.Langlands.Witt

variable {G : Ground} {F : FieldOver G}
local notation "O" => F.osc.ball
local notation "res" => unitBall.residue F.K
open Sampling

variable (F) (I : Type)

structure Note where
  rank : ℕ
  f : (I ⊕ I → O) → O

variable {F I}

def TunePair (N : I → Note F I) : Prop :=
  ∀ i : I,
    (∃ n : ℕ, ∃ p : MvPolynomial (I ⊕ I) O,
      ∀ z, p.eval z = (N i).f z ^ (G.p ^ n)) ∧
    ∀ (x y y' : I → O),
      (∀ j, (N j).rank < (N i).rank → res (y j) = res (y' j)) →
      res ((N i).f (Sum.elim x y)) - res ((N i).f (Sum.elim x y')) = res (y i) - res (y' i)

lemma hear [Finite I] (N : I → Note F I) (h : TunePair N) :
    ∃ s : Sieve I F.K, s.Monic ∧
      ∀ i t x y, ‖(N i).f (Sum.elim x y)‖ ≤ Real.exp (-t) ↔
        ‖s.run x y i‖ ≤ Real.exp (-(s.Q * t)) := by
  choose n p hp using fun i => (h i).1
  obtain ⟨d,hd⟩ := (Set.finite_range n).bddAbove
  let Q := G.p ^ d
  have hQ : 0 < Q := pow_pos (Nat.Prime.pos Fact.out) _
  let s : Sieve I F.K := ⟨Q, hQ, fun i => p i ^ G.p ^ (d - n i), fun i => (N i).rank⟩
  have run (i x y) : s.run x y i = (N i).f (Sum.elim x y) ^ Q := by
    unfold Sieve.run
    dsimp only [s]
    rw [map_pow,hp,← pow_mul, ← pow_add, Nat.add_sub_of_le (hd (Set.mem_range_self i))]
  refine ⟨s, ?_, fun i t x y => ?_⟩
  · intro i x y y' k
    have hz := (h i).2 x y y' (fun j hj => by
      rw [← sub_eq_zero,← map_sub,unitBall.residue_eq_zero]
      exact k j hj)
    rw [run,run,sub_sub_sub_comm, ← unitBall.residue_eq_zero,map_sub,sub_eq_zero]
    simp only [map_sub,map_pow,s,Q]
    rw [← sub_pow_char_pow, hz,sub_pow_char_pow]
  · rw [run, norm_pow, ← mul_neg, Real.exp_nat_mul]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le hQ.ne').symm

open MvPolynomial

lemma hush [TriangularLaw] [Finite I] (s : Sieve I F.K) (h : s.Monic) (x : I → O) :
    ∃ y, ∀ i, s.run x y i = 0 := by
  let := Fintype.ofFinite I
  let e := Fintype.equivFin I
  let := LinearOrder.lift' (fun i => toLex (s.rank i, e i))
    (fun i j h => e.injective (congrArg (fun z => (ofLex z).2) h))
  have lt {i j} (k : s.rank i < s.rank j) : i < j := Prod.Lex.left _ _ k
  let g := (unitBall F.K).subtype
  let p (i) := (s.f i).eval₂ (C.comp g) (Sum.elim (fun j => C (g (x j))) X)
  let f (y : I → F.K) (i) := (p i).eval y
  have run (y : I → O) (i) : f (g ∘ y) i = g (s.run x y i) := by
    rw [Sieve.run,eval₂_comp]
    unfold f p
    rw [eval_eval₂]
    congr 1
    · exact RingHom.ext fun _ => eval_C _
    funext j
    cases j <;> simp
  have lift {z : I → F.K} (hz : InDisk z) : ∃ y, g ∘ y = z :=
    ⟨fun i => ⟨_,hz i⟩,rfl⟩
  have mono : MonOfPower s.Q f := by
    constructor
    · intro z hz i
      obtain ⟨y,rfl⟩ := lift hz
      rw [run]
      exact (s.run x y i).property
    intro i z v hz hv k
    obtain ⟨y,rfl⟩ := lift hz
    obtain ⟨w,rfl⟩ := lift hv
    rw [run,run]
    exact h i x y w (fun j hj => k j (lt hj))
  obtain ⟨z,hz,zero⟩ := TriangularLaw.solve s.pos mono (fun i => ⟨_,fun _ _ => rfl⟩)
  obtain ⟨y,rfl⟩ := lift hz
  refine ⟨y, fun i => Subtype.ext ?_⟩
  change g _ = 0
  rw [← run,zero]; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof
