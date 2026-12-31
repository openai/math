module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap.SoftSong
import OAI.AlgebraicGeometry.Langlands.Berk.Levels
import OAI.AlgebraicGeometry.Langlands.Berk.BoxCurve

/-!
# Annulus comparison for a rhyme
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands.Affinoid

namespace Cap

open AlgebraicGeometry.Langlands
open Silk

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] {r : ℕ}


open Canvas Berk

variable {n : ℕ} {F : Canvas K r n} {ω s : ℝ} {v : Vec r K → ℝ}

def Reach (y : Vec r K) (n : ℕ) (h : ℝ) : Prop := ∀ i, ‖y i‖ ≤ Real.exp h ^ (n-r)

lemma reachable {x y : Vec r K} (g : F.Shows x y) {h : ℝ} (h0 : 0 ≤ h)
    (hs : n * h < ω) (hy : Reach y n h) :
    Around ω x ∧ ∀ i, -h ≤ heights x i := by
  have one : 1 ≤ Real.exp h := by simpa
  have hw : h < ω :=
    (le_mul_of_one_le_left h0 (by exact_mod_cast F.pos)).trans_lt hs
  have hi := show_bound g _ one hy
  have lo (i) : Real.exp (-ω) < ‖x i‖ := by
    apply lt_of_lt_of_le (Real.exp_lt_exp.mpr (neg_lt_neg hs))
    rw [Real.exp_neg, Real.exp_nat_mul, inv_le_iff_one_le_mul₀' (by positivity)]
    rw [mul_comm]
    exact show_low g _ one hy i
  exact ⟨around_exp _ (fun i => ⟨lo i,(hi i).trans_lt (Real.exp_lt_exp.mpr hw)⟩),
    fun i => neg_le_neg ((Real.log_le_iff_le_exp
      ((Real.exp_pos _).trans (lo i))).mpr (hi i))⟩

lemma Warm.loud_song (h : Warm ω s v)
    {H D c d : ℝ} (hH : 0 < H) (hw : n * (H+H) < ω)
    (vH : vg K (-H)) (hD : 0 ≤ D) (vD : vg K D)
    (outer : c - d * ((n:ℝ)-r) * H ≤ n ^ r * (s * (-H)))
    (inner : ∀ {y z}, F.Rhyme y z → (∀ i, ‖y i‖ = Real.exp (-D)) →
       c + d * D ≤ ∑ i, v (z i))
    {y z} (ry : F.Rhyme y z) (dy : Spin y) :
    c ≤ ∑ i, v (z i) := by
  let R := Real.exp H ^ (n-r)
  let R' := Real.exp (H+H) ^ (n-r)
  have lt : R < R' := pow_lt_pow_left₀ (Real.exp_lt_exp.mpr (by linarith))
    (Real.exp_pos _).le (Nat.sub_pos_of_lt F.size).ne'
  have hi : 1 ≤ R := one_le_pow₀ (by simpa using hH.le)
  have lo : Real.exp (-D) ≤ 1 := by simpa
  have vr : ∃ x : K, ‖x‖ = R := by
    obtain ⟨x,hx⟩ := vH
    exact ⟨x ^ (n-r), by simp [R,hx]⟩
  obtain ⟨b,hb⟩ := annulus_box (Real.exp_pos _) (lo.trans hi) vD vr
  obtain ⟨A,t,e,ca,m,sub,up⟩ := neighborhood_curve b
    (isOpen_lt (BLine.continuous_eval 0) (continuous_const (y := R')))
    (by rw [hb]; exact fun x hx => hx.2.trans_lt lt)
  rw [hb] at sub
  have mt : m.point 1 t = 1 := m.point_apply (interior_subset (sub (by simpa using And.intro lo hi)))
  let a i := t * algebraMap K A (y i)
  have rya : F.Rhyme (m.point 1 ∘ a) z := by
    rw [show m.point 1 ∘ a = y by ext; simp [a,mt]]
    exact ry
  obtain ⟨B,f,u,p,cb,hf,-,eu,hp,eu',-⟩ := sing ca _ a rya
  have ut : u (f t) = 1 := by rw [← AlgHom.comp_apply, eu, mt]
  have bd (w : B →ₐ[K] K) (i) : ‖(w ∘ f ∘ a) i‖ = ‖w (f t)‖ := by
    simp [a,norm_mul,dy i]
  have ar (i) (w : B →ₐ[K] K) : Around ω (w ∘ p i) := by
    have q : ‖w (f t)‖ < R' := by simpa using up (w.comp f)
    exact (reachable ((hp.map w).shows i) (by positivity) hw
      (fun i => (bd w i).le.trans q.le)).1
  have : Nonempty (Fin (n^r)) := ⟨⟨0,pow_pos F.pos _⟩⟩
  have ps := h.total cb Finset.univ p ar
  have mono : {x : Berk B | x (f t) ∈ Set.Icc (Real.exp (-D)) R} ⊆ Berk.inner K B := by
    intro x hx
    apply (map_mem_inner_iff f hf x).mp
    apply m.mem_inner
    apply sub
    change map f x (t - algebraMap K A 0) ∈ Set.Icc _ _
    rw [map_zero,sub_zero]
    exact hx
  have bound (w : B →ₐ[K] K) (e : ‖w (f t)‖ = Real.exp (-D) ∨ ‖w (f t)‖ = R) :
      -(∑ i, v (w ∘ p i)) ≤ -c + d * Real.log ‖w (f t)‖ := by
    rcases e with e|e
    · rw [e,Real.log_exp]
      have := inner (hp.map w) (fun i => (bd w i).trans e)
      linarith
    · rw [e, Real.log_pow,Real.log_exp,Nat.cast_sub F.size.le]
      have wh : n * H < ω := by
        apply lt_of_le_of_lt _ hw
        gcongr
        linarith
      have lb (i) : s * -H ≤ v (w ∘ p i) :=
        h.slope _ (ar i w) _ (by linarith)
          (reachable ((hp.map w).shows i) hH.le wh (fun i => (bd w i).le.trans e.le)).2
      have lb' : (n:ℝ)^r * (s * -H) ≤ ∑ i, v (w ∘ p i) := by
        simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => lb i)
      linarith
  have := (ps.mono mono).annulus (Real.exp_pos _) vD vr bound u
    (by rw [ut, norm_one]; exact ⟨lo,hi⟩)
  simpa [ut,eu'] using this

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap
