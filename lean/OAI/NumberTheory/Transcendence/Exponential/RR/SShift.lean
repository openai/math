module

public import OAI.NumberTheory.Transcendence.Exponential.RR.SArithmetic
public import OAI.NumberTheory.Transcendence.Exponential.RR.SPascal
import OAI.NumberTheory.Transcendence.MatrixApprox.Tensor
import OAI.NumberTheory.Transcendence.Curves.Continuation.Cut

/-!
# Rewiring programs at a finite place
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.S

open Matrix MatrixApprox PowerSeries
open Real (exp)
open scoped Kronecker

variable {V H : Type} {L m n N : ℕ}

section

variable {k k' : Type*} [CommRing k] [CommRing k']

lemma tail_C_mul {W : Type} [Fintype V] (B : Matrix W V k) (A : Matrix V H (PowerSeries k))
    (m n : ℕ) :
    tail m n (B.map C * A) = (B ⊗ₖ 1) * tail m n A := by
  ext
  simp [tail, mul_apply, coeff_C_mul, Fintype.sum_prod_type, one_apply]

def Program.shift (s : Program L m n k) (δ : k) (N : ℕ) : Program L N N k :=
  s.rewire (translateMat m N δ) (flipT (translateMat n N δ))

lemma Program.map_shift (s : Program L m n k) (δ : k) (N : ℕ) (σ : k →+* k') :
    (s.shift δ N).map σ = (s.map σ).shift (σ δ) N := by
  rw [shift, shift, map_rewire, translateMat_map, translateMat_map]
  rfl

end

variable [Fintype V] [DecidableEq V] [Fintype H]
variable {P ε p Q : ℝ}

/-- Around `δ`, approximate the program at the original center by a shifted program. -/
lemma Shift.approx {k : Type} [NormedField k] [IsUltrametricDist k] [CompleteSpace k]
    {δ : k} {F G : Port V H k} {T : Coord V V k}
    (h : Shift P ε δ F G T) (hε : 0 ≤ ε)
    {s : Program L m n k} (hs : s.Small p) (hmn : 2*(m+n) ≤ N)
    (hQ : 4*P - 38*ε*N + 2*p ≤ -Q) :
    MatSmall (-Q) ((wide T _).change (wide T _) ((s.shift δ N).run G) - s.run F) := by
  classical
  let : Fact (0 < exp (-ε)) := ⟨Real.exp_pos _⟩
  obtain ⟨hδ,hT,hd,a,b,ha,hb,hGa,hGb,hFa,hFb⟩ := h
  let S := tail m n ((a.map (Tate.translate hd)).map Tate.forget) *
    jetMat n ((b.map (Tate.translate hd)).map Tate.forget)
  let S' := dup V (translateMat m N δ) * G.rsp N N *
    dup V (flipT (translateMat n N δ))
  have hsmall : MatSmall (2*P - 38*ε*N) (S' - S) := by
    unfold S' Port.rsp
    rw [hGa,hGb]
    exact translate_rsp hε hδ hd ha hb hmn
  have e : F.rsp m n = (wide T _).change (wide T _) S := by
    simp only [Port.rsp, hFa,hFb, jetMat_mul, tail_C_mul, jetMat_C, Coord.change,
      wide_mat, wide_inv, Matrix.mul_assoc, S]
  rw [Program.run, Program.shift, Program.exec_rewire, Program.run, e, ← Program.change_exec]
  change MatSmall _ ((wide T _).change (wide T _) (s.exec S') -
    (wide T _).change (wide T _) (s.exec S))
  rw [Coord.change, Coord.change, ← Matrix.sub_mul, ← Matrix.mul_sub,
    Program.exec, Program.exec, add_sub_add_left_eq_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have ht := wide_small (Fin L) hT
  exact ((ht.1.mul_ultra (((dup_small V hs.v).mul_ultra hsmall).mul_ultra
    (dup_small V hs.w))).mul_ultra ht.2).mono (by linarith)

open scoped IntermediateField

lemma simple_le {Δ : qbar} {K : Subfield qbar} (h : Δ ∈ K) :
    ℚ⟮Δ⟯.toSubfield ≤ K :=
  show ℚ⟮Δ⟯ ≤ K.toIntermediateField (K := ℚ) (by intro x; simp) from
    IntermediateField.adjoin_simple_le_iff.mpr h

lemma simple_nf (Δ : qbar) : NumberField ℚ⟮Δ⟯ := by
  have := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) Δ).isIntegral
  exact ⟨⟩

private lemma translate_cash (Δ : qbar) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ {K : Subfield qbar}, Δ ∈ K →
      ∀ m N : ℕ, Cash K (b*N) (translateMat m N Δ) := by
  have := simple_nf Δ
  let d := Module.finrank ℚ ℚ⟮Δ⟯
  have hd : (1:ℝ) ≤ d := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := ℚ⟮Δ⟯))
  refine ⟨d * (1 + Arith.height Δ),
    one_le_mul_of_one_le_of_one_le hd (by linarith [Arith.height_nonneg Δ]),
    fun h m N => ?_⟩
  rw [mul_assoc]
  exact (Cash.of_numberField _ (translateMat_height m N Δ) (fun i j => by
    rw [translateMat_apply]
    exact mul_mem (natCast_mem ..) (pow_mem
      (IntermediateField.mem_adjoin_simple_self _ _) _))).enlarge (simple_le h)

/-- Uniform shift theorem for programs. The bound is linear in
the maximum of requested precision, original program cost bound, and P. -/
lemma shift_program (Δ : qbar) (hε : 0 < ε) :
    ∃ k : ℝ, 1 ≤ k ∧
    ∀ {V H : Type} [Fintype V] [DecidableEq V] [Fintype H]
      {P Q p : ℝ}, 1 ≤ p → P ≤ p → Q ≤ p →
    ∀ {K : Subfield qbar}, Δ ∈ K →
    ∀ {L m n} {s : Program L m n qbar}, s.Ready K p →
    ∀ (F G : Port V H qbar),
    ∃ (N : ℕ) (u : Program L N N qbar), u.Ready K (k*p) ∧
      ∀ {ℓ : ℕ} [Fact ℓ.Prime] (σ : qbar →+* ℂ_[ℓ]) T,
        Shift P ε (σ Δ) (F.map σ) (G.map σ) T →
        MatSmall (-Q) ((wide T _).change (wide T _) ((u.run G).map σ) - (s.run F).map σ) := by
  obtain ⟨b,hb,cash⟩ := translate_cash Δ
  let c := max 4 ε⁻¹
  have hc : 4 ≤ c := le_max_left ..
  have hcε : 1 ≤ c*ε :=
    (div_le_iff₀ hε).mp (by rw [one_div]; exact le_max_right ..)
  refine ⟨2 + b*(c+1), by nlinarith, ?_⟩
  intro V H _ _ _ P Q p hp hP hQ K hΔ L m n s hs F G
  let N := ⌈c*p⌉₊
  have hN : c*p ≤ N := Nat.le_ceil _
  have hN' : (N:ℝ) ≤ (c+1)*p := by
    dsimp [N]; linarith [Nat.ceil_lt_add_one (by nlinarith : 0 ≤ c*p)]
  refine ⟨N,s.shift Δ N,?_,?_⟩
  · have hn : (N:ℝ) ≤ b*N := le_mul_of_one_le_left (Nat.cast_nonneg _) hb
    apply Program.Ready.mono
    · exact hs.rewire (cash hΔ m N)
        ((cash hΔ n N).restrict (fun i j => Or.inr ⟨_,_,(flipT_apply ..)⟩))
        hn hn
    · nlinarith only [mul_le_mul_of_nonneg_left hN' (by linarith : 0 ≤ b)]
  · intro ℓ _ σ T h
    rw [← Program.run_map, ← Program.run_map, Program.map_shift]
    refine h.approx hε.le (hs.padic _) ?_ ?_
    · rw [← Nat.cast_le (α := ℝ)]
      push_cast; nlinarith [hs.m_le, hs.n_le]
    · have he : p ≤ ε*N := by
        calc
          p ≤ c*ε*p := le_mul_of_one_le_left (by linarith) hcε
          _ = ε*(c*p) := by ring
          _ ≤ ε*N := by gcongr
      linarith

end OAI.NumberTheory.Transcendence.Exponential.RR.S
