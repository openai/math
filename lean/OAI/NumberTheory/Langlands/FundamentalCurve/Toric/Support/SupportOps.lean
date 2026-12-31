module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Support
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Admit.AdmitBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.Zip

/-!
# Support under scaling and concatenation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}
variable [NeutralTensor R] {p : Bank R rel} {S : Cell rel A}

namespace Support
open BS

variable {F : BS (B ⊗ᵣ A)} {v : ℝ}

lemma bound (s : Support p S F v)
    {G : BS (C ⊗ᵣ A)} (a : Admit p S G) :
    F.apart G ^ 2 ≤ 2 * (G.sq - v) := by
  apply le_of_forall_pos_le_add
  intro ε e
  obtain ⟨_,H,_,b⟩ := s.project a (ε/2) (by positivity)
  refine (pow_le_pow_left₀ (apart_nonneg ..) (F.apart_triangle H G) 2).trans ?_
  nlinarith [sq_nonneg (F.apart H - H.apart G)]

private lemma zero_apart (G : BS (C ⊗ᵣ A)) :
    (0 : BS (B ⊗ᵣ A)).apart G ^ 2 = G.sq := by
  rw [apart, show (0 : BS (B ⊗ᵣ A)).pad C = 0 by simp [pad, widen],
    d_comm, d_zero_sq, sq_widen]

lemma zero : Support p S (0 : BS (B ⊗ᵣ A)) 0 :=
  ⟨mean_zero, fun _ ε e => ⟨B,0,mean_zero, by
    rw [zero_apart, zero_apart, sq_zero]; linarith⟩⟩

lemma mono (s : Support p S F v) {u : ℝ} (h : u ≤ v) : Support p S F u :=
  ⟨s.mean, fun a ε e => by
    obtain ⟨_,H,m,b⟩ := s.project a ε e
    exact ⟨_, H, m, by linarith⟩⟩

lemma scale (s : Support p S F v) {r : ℝ} (h : 0 ≤ r) :
    Support p (S.scale r) (F.scale r) (r^2 * v) := by
  rcases h.eq_or_lt with hr|hr
  · subst r; simp; exact zero
  refine ⟨by rw [mean_scale _ h, s.mean, mul_zero], ?_⟩
  intro E G a ε e
  obtain ⟨_, H,m,b⟩ := s.project (a.unscale hr) (ε/r^2) (by positivity)
  refine ⟨_, H.scale r, by rw [mean_scale _ h, m, mul_zero], ?_⟩
  rw [← show (G.scale r⁻¹).scale r = G by
      rw [scale_scale _ (by positivity) h, mul_inv_cancel₀ hr.ne', scale_one],
    apart_scale _ _ h, apart_scale _ _ h, sq_scale _ h, mul_pow, mul_pow, ← mul_add]
  refine (mul_le_mul_of_nonneg_left b (sq_nonneg r)).trans_eq ?_
  rw [mul_add, mul_sub, mul_div_cancel₀ ε (pow_ne_zero 2 hr.ne')]

lemma zip [Fintype ι] (api : AdmitEstimates p)
    {T : Cell rel C} {G : BS (D ⊗ᵣ C)} {u : ℝ}
    (hs : S.Legal) (ht : T.Legal)
    (s : Support p S F v) (t : Support p T G u) :
    Support p (S.tensor T) (F.zip G) (v+u) := by
  refine ⟨by rw [mean_zip, s.mean, t.mean, add_zero], ?_⟩
  intro E Z a ε e
  obtain ⟨l,r⟩ := api.restrict hs ht a
  obtain ⟨_, H,m,b⟩ := s.project l (ε/2) (by positivity)
  obtain ⟨_, K,n,c⟩ := t.project r (ε/2) (by positivity)
  refine ⟨_, H.zip K, by rw [mean_zip, m, n, add_zero], ?_⟩
  rw [apart_sq_zip, s.mean, m, sub_zero, zero_mul, mul_zero, add_zero]
  linarith [apart_zip_test H K Z m,
    show Z.fst.sq = Z.sq by simp [fst], show Z.snd.sq = Z.sq by simp [snd]]

end Support
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
