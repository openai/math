module

public import OAI.NumberTheory.Langlands.Price.Highland.Arc
import Mathlib.Topology.Algebra.Polynomial
import OAI.NumberTheory.Langlands.Price.PivotArc
import OAI.NumberTheory.Langlands.Price.Scale

/-!
# Boundary estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price.Highland

open Complex (I)
open Filter Topology Set
open CategoryTheory

variable {C : TriCat.{0}} {P : ℂ → Price C} {F : C → Polynomial ℂ} {D d : ℕ} {A Y : ℝ}
variable {N : TriCat.{0}} {Q : Price N} {L : C.Obj ⥤ N.Obj}
variable {a δ r : ℝ}

lemma charge_residue (p : Drop P F D d Y A) (h : ReadsBoundary P a Q L) (X) :
    Q.Z (L.obj X) = (F X).eval (-a : ℂ) := by
  have t : Tendsto (fun y : ℝ => (⟨-a,y⟩ : ℂ)) (𝓝[>] 0) (𝓝 (-a : ℂ)) := by
    simp_rw [Complex.mk_eq_add_mul_I]
    simpa using tendsto_const_nhds (x := ((-a : ℝ) : ℂ)) |>.add
      (((Complex.continuous_ofReal.tendsto 0).mono_left
        (show 𝓝[>] 0 ≤ _ from nhdsWithin_le_nhds)).mul_const I)
  apply tendsto_nhds_unique (h.charge X)
  refine (((F X).continuous.tendsto _).comp t).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy using p.poly.eval hy X

lemma shore_mass (p : Drop P F D d Y A) (ap : 0 < a) {t : ℝ} (tp : 0 < t)
    (ar : a/t ≤ r) (h : ReadsBoundary P a Q L) (X) :
    Q.mass (L.obj X) ≤ Real.exp (D*r) * (P (alt t)).mass X := by
  apply le_of_tendsto (h.mass X)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds tp)]
    with y hy yt
  apply (p.vertical.mass (z := ⟨-a,y⟩) (w := ⟨-a,t⟩) hy yt rfl X).trans
  have k := (p.vertical.close (above tp) (w := ⟨-a,t⟩) tp).mass X
  apply k.trans
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) ((P _).mass_nonneg X)
  simp [alt,Complex.mk_eq_add_mul_I,abs_of_pos ap, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ar (by positivity)

variable {q ℓ : ℝ} {X : C}

lemma shore_ge (h : ReadsBoundary P a Q L)
    (k : ∀ᶠ y in 𝓝[>] (0 : ℝ), (P ⟨-a,y⟩).Ge q X) :
    Q.Ge q (L.obj X) := by
  rw [Q.ge_iff_r]
  intro v w
  apply tendsto_nhds_unique (h.r v X)
  apply tendsto_const_nhds.congr'
  filter_upwards [k] with y i using ((P _).ge_iff_r.mp i v w).symm

lemma shore_low (h : ReadsBoundary P a Q L)
    (k : ∀ᶠ y in 𝓝[>] (0 : ℝ), (P ⟨-a,y⟩).Low q X) :
    Q.Low q (L.obj X) := by
  rw [Q.low_iff_r]
  intro v w
  apply tendsto_nhds_unique (h.r v X)
  apply tendsto_const_nhds.congr'
  filter_upwards [k] with y i using ((P _).low_iff_r.mp i v w).symm

lemma shore_sends (p : Drop P F D d Y A) (h : ReadsBoundary P a Q L) {z} (hz : z ∈ uhp) :
    (P z).Sends Q L D where
  ge _ _ k := by
    apply shore_ge h
    filter_upwards [self_mem_nhdsWithin] with y hy using (p.vertical.disp hz (w := ⟨-a,y⟩) hy).sends.ge k
  low _ _ k := by
    apply shore_low h
    filter_upwards [self_mem_nhdsWithin] with y hy using (p.vertical.disp hz (w := ⟨-a,y⟩) hy).low k

lemma coarse (p : Drop P F D d Y A) (s : 0 < δ) {v} (hv : v ∈ uhp) {w} (hw : w ∈ uhp) :
    (zoom P d δ v).Disp (P w) (2*D) := by
  have k : (P (δ*v)).Disp (zoom P d δ v) |angle d v| := disp_scale ..
  apply (k.symm.trans (p.vertical.disp (scale_in s hv) hw)).mono
  rw [abs_of_nonneg (angle_nonneg _ _)]
  linarith [angle_le d hv, show (d : ℝ) ≤ D by exact_mod_cast p.d_le]

lemma coarse_sends (p : Drop P F D d Y A) (h : ReadsBoundary P a Q L) (s : 0 < δ)
    {v} (hv : v ∈ uhp) :
    (zoom P d δ v).Sends Q L (2*D) where
  ge _ _ k := by
    apply shore_ge h
    filter_upwards [self_mem_nhdsWithin] with y hy using (coarse p s hv hy).sends.ge k
  low _ _ k := by
    apply shore_low h
    filter_upwards [self_mem_nhdsWithin] with y hy using (coarse p s hv hy).low k

variable {v : ℂ} {ε : ℝ}

private lemma rate {w : ℂ} (sp : 0 < δ) (y : w.im ≤ δ*v.im) :
    ((δ*v).im + w.im) / (δ/2) ≤ 4*v.im := by
  rw [div_le_iff₀ (by positivity)]
  simp; linarith

lemma from_left (p : Drop P F D d Y A) (h : ReadsBoundary P a Q L)
    (sp : 0 < δ) (sa : δ ≤ a)
    (u : v ∈ uhp) (x : v.re = -1/2) (small : angle d v + D*(4*v.im) ≤ ε)
    (k : (zoom P d δ v).Ge q X) :
    Q.Ge (q-ε) (L.obj X) := by
  have g : (P (δ*v)).Ge (q-angle d v) X := (scale_ge ..).mp k
  apply shore_ge h
  have y := mul_pos sp (show 0 < v.im from u)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds y)]
    with t ht ty
  let w : ℂ := ⟨-a,t⟩
  have b : (P w).UpperLoss (P (δ*v)) (D*(4*v.im)) := by
    refine (p.vertical.bridge (z := w) ht (scale_in sp u)
      (half_pos sp) (by simp [w,x];linarith)).mono ?_
    rw [add_comm w.im]
    exact mul_le_mul_of_nonneg_left (rate sp ty) (by positivity)
  intro r l
  have g' : (P (δ*v)).High (r + D*(4*v.im)) X := g (by linarith)
  simpa using b.high g'

lemma past (p : Drop P F D d Y A) (h : ReadsBoundary P δ Q L)
    (sp : 0 < δ) (u : v ∈ uhp) (x : v.re = -2) (small : angle d v + D*(4*v.im) ≤ ε)
    (k : (zoom P d δ v).Low q X) :
    Q.Low (q+ε) (L.obj X) := by
  have g : (P (δ*v)).Low (q-angle d v) X := (scale_low ..).mp k
  apply shore_low h
  have y := mul_pos sp (show 0 < v.im from u)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds y)]
    with t ht ty
  let w : ℂ := ⟨-δ,t⟩
  have b : (P (δ*v)).UpperLoss (P w) (D*(4*v.im)) :=
    (p.vertical.bridge (scale_in sp u) (w := w) ht
      (half_pos sp) (by simp [w,x];linarith)).mono
        (mul_le_mul_of_nonneg_left (rate sp ty) (by positivity))
  exact (P w).low_mono (b g) (by linarith [angle_nonneg d v])

lemma from_right (p : Drop P F D d Y A) (h : ReadsBoundary P a Q L)
    (sp : 0 < δ) (sa : δ ≤ a)
    (u : v ∈ uhp) (x : v.re = 1) (small : (d - angle d v) + D*(4*v.im) ≤ ε)
    (k : (zoom P d δ v).Low q X) :
    Q.Low (q + (skid D A * (a/Y)^slope D + ε)) (L.obj X) := by
  have g : (P (δ*v)).Low (q-angle d v) X := (scale_low ..).mp k
  apply shore_low h
  have y := mul_pos sp (show 0 < v.im from u)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds y)]
    with t ht ty
  let w : ℂ := ⟨-a,t⟩
  have vp := scale_in sp u
  apply (P w).low_mono
    (skid_bridge p (sp.trans_le sa) (scale_in sp u) (w := w) ht
      (by simpa [x]) le_rfl g)
  have l : ((δ*v).im + w.im) / a ≤ 4*v.im :=
    (div_le_div_of_nonneg_left (add_nonneg (le_of_lt vp) (le_of_lt ht)) (half_pos sp)
      ((half_lt_self sp).le.trans sa)).trans (rate (v := v) (w := w) sp ty)
  linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) D)]

end OAI.NumberTheory.Langlands.Price.Highland
