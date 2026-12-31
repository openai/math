module

public import OAI.NumberTheory.Langlands.Probe.Meshes
import OAI.NumberTheory.Langlands.Tail

/-!
# Reflection of tail estimates

P4 `windows:boxerror`, reflection as in manuscript. Box error estimate by
pointwise cut rather than bar resolution.
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory

section

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D} {F : C ⥤ D} {ε : ℝ}
  (h : MeshMatch P Q F ε) (he : 0 < ε) (le : ε ≤ 1/4)

include h he le

private lemma charge_cost {X : C} {K : ℝ} (hK : 0 ≤ K)
    (bound : ∀ d : ℝ, 0 < d → d ≤ ε → d ≤ 1/4 →
      Real.sin (Real.pi*d) * Q.mass (F.obj X) ≤ 2*K) :
    P.mass X ≤ (2 * ε⁻¹) * K := by
  have hu := tailConst_bound he hK bound
  rw [tailConst, min_eq_left le] at hu
  rw [mul_assoc]
  exact (h.recover X).trans (by gcongr)

lemma MeshMatch.lower_of_ext {X H L p} (t : D.ext H (F.obj X) L) (high : Q.Ge p H) :
    P.mass (P.lower (p - 2 * ε) X) ≤ (2 * ε⁻¹) * Q.mass L := by
  let q := p - 2 * ε
  refine charge_cost h he le (Q.mass_nonneg _) (fun d hd hdε small => ?_)
  change _ * Q.mass (F.obj (P.lower q X)) ≤ _
  have low : Q.Low (p - d) (F.obj (P.lower q X)) :=
    Q.low_mono (h.sends.low (P.lower_low q X)) (by dsimp [q]; linarith)
  apply (Q.tailLo_large hd small low).trans
  obtain ⟨U, s⟩ := C.exists_susp (P.upper q X)
  apply (Q.tailLo_triangle p (((P.cut q X).ext.rot s).map h.exact)).trans
  have up : P.High (p + ε) U :=
    P.high_shift s (P.upper_high q X) (by dsimp [q]; linarith)
  have up' : Q.Ge p (F.obj U) := by simpa using h.sends.ge (P.high_ge up)
  rw [Q.tailLo_ge up', add_zero]
  apply (Q.tailLo_triangle p t).trans
  rw [Q.tailLo_ge high, zero_add]
  exact Q.tailLo_le p L

lemma MeshMatch.upper_of_ext {X H L p} (t : D.ext H (F.obj X) L) (low : Q.Low p L) :
    P.mass (P.upper (p + 2 * ε) X) ≤ (2 * ε⁻¹) * Q.mass H := by
  let q := p + 2 * ε
  refine charge_cost h he le (Q.mass_nonneg _) (fun d hd hdε small => ?_)
  change _ * Q.mass (F.obj (P.upper q X)) ≤ _
  have high : Q.Ge (p + d) (F.obj (P.upper q X)) :=
    fun _ l => h.sends.ge (P.high_ge (P.upper_high q X)) (by dsimp [q]; linarith)
  apply (Q.tailUp_large hd small high).trans
  obtain ⟨U, s⟩ := C.exists_loop (P.lower q X)
  apply (Q.tailUp_triangle p (((P.cut q X).ext.rot' s).map h.exact)).trans
  have lo : P.Low (p - ε) U :=
    P.low_shift s (P.lower_low q X) (by dsimp [q]; linarith)
  have lo' : Q.Low p (F.obj U) := by simpa using h.sends.low lo
  rw [Q.tailUp_low lo', zero_add]
  apply (Q.tailUp_triangle p t).trans
  rw [Q.tailUp_low low, add_zero]
  exact Q.tailUp_le p H

end

section

variable {ι : Type} [Fintype ι] {d : ι → ℕ} {z : ι → ℂ} {x : ι → ℤ}
  {C D A : TriCat.{0}} {V : Price C} {P : Price A} {Q : Price D}
  {Δ : (ι → ℤ) → D ⥤ A} {F : C ⥤ D} {ε R : ℝ} {cost : ℝ → ℝ}
  (mesh : MeshAccuracy d Δ P Q z ε cost)
  (cuts : Boxed d Δ)
  (proj : MeshMatch V Q F ε)
  (he : 0 < ε) (le : ε ≤ 1/4)
  (near : Near z x R)
  {X : C} {p e : ℝ} (he' : 0 ≤ e)

include mesh cuts proj he le near he'

lemma MeshAccuracy.lower
    (bound : ∀ y ∈ box d x, P.mass (P.lower p ((Δ y).obj (F.obj X))) ≤ e) :
    V.mass (V.lower (p - left d z (realInt x) - ε - 2 * ε) X) ≤ (2 * ε⁻¹ * cost R) * e := by
  obtain ⟨H,L,t,hu,ll⟩ := cuts.cut x P.toCuts p (F.obj X)
  apply (proj.lower_of_ext he le t (mesh.recover_ge x
    (fun y hy => P.high_ge (hu y hy)))).trans
  rw [mul_assoc _ (cost R)]
  refine mul_le_mul_of_nonneg_left (mesh.recover_mass near L he' (fun y hy => ?_))
    (by positivity)
  have c : P.IsCut p _ _ _ := ⟨hu y hy, ll y hy, t.map (cuts.exact y)⟩
  rw [← P.mass_iso c.lower.some]
  exact bound y hy

lemma MeshAccuracy.upper
    (bound : ∀ y ∈ box d x, P.mass (P.upper p ((Δ y).obj (F.obj X))) ≤ e) :
    V.mass (V.upper (p + right d z (realInt x) + ε + 2 * ε) X) ≤ (2 * ε⁻¹ * cost R) * e := by
  obtain ⟨H,L,t,hu,ll⟩ := cuts.cut x P.toCuts p (F.obj X)
  apply (proj.upper_of_ext he le t (mesh.recover_low x ll)).trans
  rw [mul_assoc _ (cost R)]
  refine mul_le_mul_of_nonneg_left (mesh.recover_mass near H he' (fun y hy => ?_))
    (by positivity)
  have c : P.IsCut p _ _ _ := ⟨hu y hy, ll y hy, t.map (cuts.exact y)⟩
  rw [← P.mass_iso c.upper.some]
  exact bound y hy

end

end OAI.NumberTheory.Langlands.Probe
