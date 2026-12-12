module

public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Growth
public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Analyticity

/-! # Local estimates via disks -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves PowerSeries Real Metric

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

variable {H J B : ℝ}

namespace Build

lemma hd_mul {H : ℝ} (h : 1 ≤ H) (D : ℕ) : D ≤ H*(D : ℝ) :=
  le_mul_of_one_le_left (by positivity) h

variable [Fintype Z] [DecidableEq Z] {p w : Point A Z} {q : ℂ}

lemma GrowthBound.disk (s : GrowthBound A Z H J B) (hJ : H+1 ≤ J)
    (hp : Core L H p.z) (hq : ‖q‖ ≤ exp H) (D : ℕ) (hw : Core L H w.z) :
    Disk w.z (H+1) (B+30*H*D) (fun z => sheetTransport p q D (w.move z)) := by
  intro z hz
  refine ⟨analytic_sheetTransport _ _ _ _ (hw.seg hz), ?_⟩
  have hH := s.one_le
  have ht := hw.near (by linarith) hz
  refine (s.bound D hp hq (w := w.move z)
    (by rw [w.move_z ht.mem]; exact ht.mono hJ)).trans ?_
  have h : dist z p.z ≤ exp (H+1+1) :=
    dist_exp ht.1 (hp.mono (by linarith)).1
  rw [w.move_z ht.mem]
  calc
    _ ≤ exp (B+20*H*D) * exp (H+1+1) ^ (2*D) := by
        gcongr
        exact max_le (one_le_pow₀ (one_le_exp_iff.mpr (by linarith)))
          (pow_le_pow_left₀ dist_nonneg h _)
    _ ≤ _ := by
        rw [← exp_nat_mul, ← exp_add, exp_le_exp]
        push_cast
        linarith [hd_mul hH D]

lemma rows_disk {D : ℕ} {c : ℂ} {r b : ℝ}
    {T : Matrix (Fin D × Z) (Fin D × Z) ℂ}
    {f : ℂ → Matrix Z (Fin D × Z) ℂ}
    (hr : 0 ≤ r) (h : Disk c r b f)
    (he : ∀ (i j : Fin D × Z), coeff i.1.val (taylorSeries c (fun z => f z i.2 j)) = T i j) :
    ‖T‖ ≤ exp (D + (b + D*r)) := by
  refine norm_rows_exp (fun i => ?_)
  have e : tcoeff f c i.val = T.submatrix (Prod.mk i) id := by
    ext a j
    rw [tcoeff_apply h.analytic]
    exact he (i,a) j
  rw [← e]
  refine (h.cauchy _).trans ?_
  gcongr
  exact i.isLt.le

lemma GrowthBound.norm_trip (s : GrowthBound A Z H J B) (hJ : H+1 ≤ J)
    (hp : Core L H p.z) (hw : Core L H w.z) (D : ℕ) :
    ‖exactTransport p w D‖ ≤ exp (B+40*H*D) := by
  have hH := s.one_le
  refine (rows_disk (by linarith) (s.disk hJ hp hw.1 D hw) (coeff_exactTransport p w D)).trans ?_
  rw [exp_le_exp]
  linarith [hd_mul hH D]

end Build

lemma Vertex.win {P : Vertex A Z} (hH : 1 ≤ H)
    (hp : Core L H P.z) (hp' : ‖P.slope‖ ≤ exp H)
    {s} (hs : ‖s‖ ≤ exp (-(4*H))) :
    Core L (H+1) (P.atZ s).z ∧ segment ℝ P.z (P.path s) ⊆ Base L := by
  have h : dist (P.path s) P.z ≤ exp (-(H+1)) := by
    rw [dist_eq_norm, path, add_sub_cancel_left, norm_mul]
    refine (mul_le_mul hs hp' (norm_nonneg _) (exp_nonneg _)).trans ?_
    rw [← exp_add, exp_le_exp]; linarith
  have k := hp.near (by linarith) h
  rw [show P.atZ s = P.move (P.path s) from rfl, P.move_z k.mem]
  exact ⟨k,hp.seg h⟩

namespace Build.GrowthBound
variable [Fintype Z] [DecidableEq Z] {P Q : Vertex A Z}

lemma arc (u : GrowthBound A Z (H+1) J B) (hJ : H+1+1 ≤ J) (hH : 1 ≤ H)
    (hp : Core L H P.z) (hq : Core L H Q.z)
    (hp' : ‖P.slope‖ ≤ exp H) (hq' : ‖Q.slope‖ ≤ exp H)
    (D M : ℕ) {S : ℝ} (hS : 10*H ≤ S) {s} (hs : ‖s‖ ≤ exp (-S)) :
    ‖(trip P Q D M).map (Polynomial.eval s) - exactTransport (P.atZ s) (Q.atZ s) D‖ ≤
      exp (B+100*H*D + (5*H-S)*(M+1)) := by
  let f z := exactTransport (P.atZ z) (Q.atZ z) D
  have h : Disk 0 (4*H) (B+40*(H+1)*D) f := by
    intro z hz
    rw [dist_zero_right] at hz
    have a := Vertex.win hH hp hp' hz
    have b := Vertex.win hH hq hq' hz
    exact ⟨analytic_arc _ _ _ a.2 b.2,u.norm_trip hJ a.1 b.1 D⟩
  have e : (trip P Q D M).map (Polynomial.eval s) =
      ∑ k ∈ Finset.range (M+1), (s-0)^k • tcoeff f 0 k := by
    ext i j
    rw [Matrix.map_apply, Polynomial.eval_eq_sum_range'
      (Nat.lt_succ_of_le (trip_degree ..)), Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [trip, Matrix.of_apply, coeff_trunc, ite_eq_left (Finset.mem_range.mp hk),
        Matrix.smul_apply, tcoeff_apply h.analytic, smul_eq_mul, sub_zero]
    exact mul_comm ..
  rw [e]
  refine (h.tail (s := S) (by linarith) (by rwa [dist_zero_right]) (M+1)).trans ?_
  rw [exp_le_exp]
  push_cast
  linarith [hd_mul hH D, hd_mul hH M]

end Build.GrowthBound
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
