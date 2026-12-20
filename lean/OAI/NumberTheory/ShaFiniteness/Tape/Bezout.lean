module

public import OAI.NumberTheory.ShaFiniteness.Tape.LowAct
public import OAI.NumberTheory.ShaFiniteness.Op.Radix

/-!
# Coprime power separation on low digits
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness
variable {p q : Nat.Primes} {d e : ℝ}

theorem Script.bezout (D : Script) (hp : p ≠ q) (hd : 0 ≤ d) (he : 0 ≤ e) :
    ∃ g h : D.R, D.pow q e * g + D.pow p d * h = 1 ∧
      g.Good D.n ∧ g.Scalar ∧ h.Good D.n ∧ h.Scalar := by
  have h1 : (1 : D.R).Good D.n := Op.good_one
  obtain ⟨g,h,b,u,v,_,_,l,r⟩ := h1.split hp hd he (by simpa using add_nonneg hd he)
  exact ⟨g,h,b.symm,u,l.scalar Op.scalar_one',v,r.scalar Op.scalar_one'⟩

namespace Square
variable {D : Script} (S : Square D)

/-- Lift a separator of two prime digits (also a modular inverse). -/
theorem low_pow_inverse (hp : p ≠ q) (d : ℝ) (he : 0 ≤ e) :
    ∃ g : D.R, g.Good D.n ∧ g.Scalar ∧ S.lowAct p d (D.pow q e * g) = 1 := by
  rcases le_total d 0 with hd|hd
  · exact ⟨1, Op.good_one, Op.scalar_one', Stage.Obj.Hom.ext fun _ => (S.subsingleton_V hd).elim ..⟩
  obtain ⟨g,h,b,hg,hs,hh,_⟩ := D.bezout hp hd he
  have k := S.lowAct_add p d ((D.good_pow q he).mul hg) ((D.good_pow p hd).mul hh)
  rw [b,S.lowAct_one,S.lowAct_mul p d (D.good_pow p hd) hh,
    S.lowAct_pow_zero p hd,zero_mul,add_zero] at k
  exact ⟨g,hg,hs,k.symm⟩

theorem low_separate (hp : p ≠ q) (d e : ℝ) :
    ∃ g : D.R, g.Good D.n ∧ g.Scalar ∧ S.lowAct p d g = 1 ∧ S.lowAct q e g = 0 := by
  rcases le_total e 0 with he|he
  · exact ⟨1, Op.good_one, Op.scalar_one', S.lowAct_one p d,
      Stage.Obj.Hom.ext fun _ => (S.subsingleton_V he).elim ..⟩
  obtain ⟨g,hg,hs,b⟩ := S.low_pow_inverse hp d he
  refine ⟨_, (D.good_pow q he).mul hg, (D.scalar_pow ..).mul hs, b, ?_⟩
  rw [S.lowAct_mul q e (D.good_pow q he) hg,S.lowAct_pow_zero q he,zero_mul]

end Square
end OAI.NumberTheory.ShaFiniteness
