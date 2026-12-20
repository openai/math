module

public import OAI.NumberTheory.RankCircuits.Assembly.MeshResidue

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology


variable {G : Scale} {J : Obj} [Testable J] {f g : J → G.R}

lemma expect_le (P : HDist J) (hf : Legal f) (hg : Legal g)
    (h : ∀ j, f j ≤ₐ[2] g j) :
    rexpect P f ≤ₐ[2] rexpect P g := by
  have := HDist.nonempty P
  obtain ⟨i,hb⟩ := (show Legal (fun j => f j - g j) by legal).exists_max
  have l := reval_mono (HDist.measure P) (by legal) (by legal) hb
  rw [reval_sub _ hf hg] at l
  change _ ≤ rexpect P (fun _ => _) at l
  rw [rexpect_const] at l
  trop only [l,h i]

structure Dither (G : Scale) (J : Obj) where
  P : HDist J
  sign : J → G.R
  u : J → G.R
  signs (j : J) : sign j = 1 ∨ sign j = -1
  bounds (j : J) : |u j| ≤ 1
  sign_legal : Legal sign
  u_legal : Legal u
  mean : rexpect P (fun j => sign j * u j) ≺ 1
  variance : rexpect P (fun j => (u j)^2 - 1/3) ≺ 1


namespace Dither
variable (U : Dither G J)

omit [Testable J] in
lemma sample (j : J) :
    ∃ i u : ℝ, (i = 1 ∨ i = -1) ∧ |u| ≤ 1 ∧ U.sign j = G.ofReal i ∧ HasSt (U.u j) u := by
  obtain ⟨i,h,hi⟩ : ∃ i : ℝ, (i = 1 ∨ i = -1) ∧ U.sign j = G.ofReal i := by
    rcases U.signs j with h|h
    · exact ⟨1,.inl rfl, by rw [h,St.cast_one]⟩
    · exact ⟨-1,.inr rfl, by rw [h,St.cast_neg,St.cast_one]⟩
  have s := has_sts (show U.u j ≼ 1 by trop only [U.bounds j])
  exact ⟨i,sts (U.u j),h,(s.abs.le .one).mpr (.of_le (U.bounds j)),hi,s⟩

attribute [legal] sign_legal u_legal

open St

lemma lower (hf : Legal f) (x : ℝ) (price : ℝ → ℝ → ℝ)
    (hprice : ∃ a b, ∀ i u : ℝ, (i = 1 ∨ i = -1) →
      price i u = x + i*u*a + (u^2-1/3)*b)
    (h : ∀ j i u, (i = 1 ∨ i = -1) → |u| ≤ 1 → U.sign j = G.ofReal i →
      HasSt (U.u j) u → G.ofReal (price i u) ≤ₐ[2] f j) :
    G.ofReal x ≤ₐ[2] rexpect U.P f := by
  obtain ⟨a,b,hp⟩ := hprice
  let F j := G.ofReal x + G.ofReal a*(U.sign j*U.u j) + G.ofReal b*((U.u j)^2-1/3)
  apply AlmostLE.trans _ (expect_le U.P (f:=F) (by legal) hf ?_)
  · unfold rexpect F
    rw [reval_add,reval_add,reval_mul,reval_mul,reval_const,HDist.mass_eq,Scale.res_one,one_mul]
    · trop only [U.mean,U.variance]
    all_goals legal
  · intro j
    obtain ⟨i,u,hi,hu,si,su⟩ := U.sample j
    refine AlmostLE.trans ?_ (h j i u hi hu si su)
    unfold F
    rw [si]
    have e : x + a*(i*u) + b*(u^2-1/3) ≤ price i u := by
      rw [hp i u hi,mul_comm a,mul_comm b]
    shadow_part G.R [su] at e
    exact e
