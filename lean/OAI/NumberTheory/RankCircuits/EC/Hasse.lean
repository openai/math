module
public import OAI.NumberTheory.RankCircuits.EC.Count
public import OAI.NumberTheory.RankCircuits.EC.Extend

/-!
# Hasse bound and Frobenius characteristic polynomial
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC
open Curve

namespace Curve.HasDegree

variable {a b : ℤ} {F G : Type*} [Field F] [AddCommGroup G] {E : Curve a b F G}
  {f g : G → G} {i j k : ℤ}

lemma congr (h : E.HasDegree f i) (eq : ∀ P, f P = g P) (d : i = j) : E.HasDegree g j :=
  (funext eq) ▸ (d ▸ h)

variable [IsAlgClosed F]

lemma line (hf : E.HasDegree f i) (hg : E.HasDegree g j)
    (hk : E.HasDegree (fun P => f P-g P) k) (m : ℤ) :
    E.HasDegree (fun P => f P + m • g P) (i + (i+j-k)*m + j*m^2) := by
  let H (n : ℤ) := E.HasDegree (fun P => f P + n • g P) (i + (i+j-k)*n + j*n^2)
  suffices H m ∧ H (m-1) from this.1
  unfold H
  induction m using Int.induction_on with
  | zero =>
    exact ⟨hf.congr (fun _ => by simp) (by ring),
      hk.congr (fun _ => by simp [sub_eq_add_neg]) (by ring)⟩
  | succ n ih =>
    refine ⟨?_,by simpa using ih.1⟩
    exact (ih.1.reflect hg (ih.2.congr (fun _ => by module) rfl)).congr
      (fun _ => by module) (by ring)

  | pred n ih =>
    refine ⟨ih.2,?_⟩
    exact (ih.2.reflect hg.neg (ih.1.congr (fun _ => by module) rfl)).congr
      (fun _ => by module) (by ring)

lemma plane (hf : E.HasDegree f i) (hg : E.HasDegree g j)
    (hk : E.HasDegree (fun P => f P-g P) k) (r m : ℤ) :
    E.HasDegree (fun P => r • f P + m • g P) (i*r^2 + (i+j-k)*r*m + j*m^2) := by
  have axis := (zero E).line hg (hg.neg.congr (fun _ => by simp) rfl) m
  have start := hf.line hg hk m
  exact (start.line hf (axis.congr (fun _ => by abel) rfl) (r-1)).congr
    (fun _ => by module) (by ring)

end Curve.HasDegree

namespace Model.Good

variable {E : Model} {p : Nat.Primes} (h : E.Good p)

theorem degree (r m : ℤ) :
    h.fiber.HasDegree (fun P => r • P + m • h.frob P)
      (r^2 + E.tr p * r * m + p.val*m^2) :=
  ((HasDegree.id _).plane h.frob_degree h.start_degree r m).congr
    (fun _ => rfl) (by rw [tr_count]; ring)

include h in
theorem hasse : E.tr p ^ 2 ≤ 4 * p.val := by
  linarith [(h.degree (-E.tr p) 2).nonneg]

/-- Degree of twice the target F²-aF+p via one parallelogram:
the opposite is the factored 2(F+1)(F-p). -/
lemma degree_char_double : h.fiber.HasDegree
    (fun P => (2:ℤ) • (h.frob (h.frob P) - E.tr p • h.frob P + (p.val:ℤ) • P)) 0 := by
  have H := (h.degree (1-p.val-E.tr p) 2).comp h.frob_degree
  have V := h.degree (2*p.val) (p.val-1-E.tr p)
  have O := (h.degree 2 2).comp (h.degree (-(p.val:ℤ)) 1)
  exact (H.reflect V (O.congr (fun P => by rw [map_add,map_zsmul,map_zsmul]; module) rfl)).congr
    (fun P => by module) (by ring)

include h in
lemma fiber_divisible (n : ℤ) (hn : n ≠ 0) (P : E.Fiber p) : ∃ Q, n • Q = P := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (ℂ ≃+* Cp p))
  obtain ⟨X,rfl⟩ := h.reduce_surj e P
  exact ⟨h.reduce e (DivisibleBy.div X n), by rw [←map_zsmul,DivisibleBy.div_cancel X hn]⟩

theorem frob_char (P : E.Fiber p) :
    h.frob (h.frob P) - E.tr p • h.frob P + p.val • P = 0 := by
  obtain ⟨Q,rfl⟩ := h.fiber_divisible 2 (by decide) P
  rw [map_zsmul,map_zsmul,←h.degree_char_double.eq_zero Q]
  module

end Model.Good
end OAI.NumberTheory.RankCircuits.EC
