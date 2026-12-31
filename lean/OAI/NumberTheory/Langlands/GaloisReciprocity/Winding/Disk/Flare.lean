module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Shade

/-!
# Building flares

An affine polynomial disk has boundary crown radius given (in the radial
limit) by a product envelope. By continuity of this envelope and density of
the value group we can target any open range between the center radius and 1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open Filter Set Topology Real
variable {p : Nat.Primes} {Λ : Type} {C : Crown p Λ}
         {x : Cp p} {a b τ : ℝ} {F : Polynomial (Cp p)}

lemma Flare.eval_small (h : Flare C a x F) {z} (hz : ‖z‖ ≤ 1) : ‖F.eval z‖ < 1 := by
  rw [Polynomial.eval_eq_sum_range]
  generalize F.natDegree + 1 = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ih ?_)
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right
      (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans_lt (h.small _)

namespace Crown

open ArithmeticGeometry.Langlands

def envelope (C : Crown p Λ) (x : Cp p) (r : ℝ) :=
  ∏ j ∈ C.tips, max r (dist x (C.root j))

lemma radius_le {w : Cp p} {r} (h : dist w x ≤ r) : C.radius w ≤ C.envelope x r := by
  refine Finset.prod_le_prod₀ (fun _ _ => dist_nonneg) fun _ _ =>
    (dist_triangle_max _ x _).trans (max_le_max h le_rfl)

lemma radius_eq {w : Cp p} (h : ∀ j ∈ C.tips, dist w x ≠ dist x (C.root j)) :
    C.radius w = C.envelope x (dist w x) :=
  Finset.prod_congr rfl fun j hj => IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ (h j hj)

lemma envelope_cont (C : Crown p Λ) (x) : Continuous (C.envelope x) := by
  unfold envelope; fun_prop

private lemma between (p : Nat.Primes) {l r : ℝ} (hr : 0 < r) (h : l < r) :
    ∃ y : Cp p, 0 < ‖y‖ ∧ l < ‖y‖ ∧ ‖y‖ < r := by
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt hr h)
  obtain ⟨a,rfl⟩ := exists_pRad_eq p hr
  obtain ⟨b,rfl⟩ := exists_pRad_eq p (max_lt_iff.mp hs).1
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (pRad_lt_pRad.mp hs')
  refine ⟨(Tilt.scale p q).sharp, ?_⟩
  rw [Tilt.norm_sharp,Tilt.norm_scale]
  exact ⟨pRad_pos p _,(max_lt_iff.mp hs).2.trans (pRad_lt_pRad.mpr hq'),pRad_lt_pRad.mpr hq⟩

lemma find_band (hx : ‖x‖ < 1) {s t : ℝ} (hs : s < t) (ht : t ≤ 1) (h : C.radius x < t) :
    ∃ y : Cp p, 0 < ‖y‖ ∧ ‖y‖ < 1 ∧ C.envelope x ‖y‖ ∈ Ioo s t := by
  have h0 : C.envelope x 0 = C.radius x :=
    Finset.prod_congr rfl fun _ _ => max_eq_right dist_nonneg
  have h1 : C.envelope x 1 = 1 :=
    Finset.prod_eq_one fun _ hi => max_eq_left (dist_lt hx hi).le
  obtain ⟨u,hu,hut⟩ := exists_between (max_lt hs h)
  obtain ⟨hsu,hxu⟩ := max_lt_iff.mp hu
  obtain ⟨r,hr,rfl⟩ := intermediate_value_Ioo zero_le_one (C.envelope_cont x).continuousOn
    (show u ∈ Ioo (C.envelope x 0) (C.envelope x 1) by
      rw [h0,h1]; exact ⟨hxu,hut.trans_le ht⟩)
  have hn : C.envelope x ⁻¹' Ioo s t ∈ 𝓝[<] r :=
    (C.envelope_cont x).continuousWithinAt (Ioo_mem_nhds hsu hut)
  obtain ⟨l,hl,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hn
  obtain ⟨y,hy,hy₁,hy₂⟩ := between p hr.1 hl
  exact ⟨y,hy,hy₂.trans hr.2,h ⟨hy₁,hy₂⟩⟩

lemma edge {b s} (h : s < C.envelope x b) :
    ∃ r < b, ∀ w, dist w x ∈ Ioo r b → s ≤ C.radius w := by
  have hn : ∀ᶠ r in 𝓝[<] b, s < C.envelope x r :=
    (C.envelope_cont x).continuousWithinAt (Ioi_mem_nhds h)
  have ha : ∀ᶠ r in 𝓝[<] b, ∀ i ∈ C.tips, r ≠ dist x (C.root i) := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    rcases lt_or_ge (dist x (C.root i)) b with hl|hl
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hl)] with r hr
      exact (mem_Ioi.mp hr).ne'
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ((mem_Iio.mp hr).trans_le hl).ne
  obtain ⟨r,hr,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hn.and ha)
  refine ⟨r,hr,fun w hw => ?_⟩
  rw [radius_eq (h hw).2]
  exact (h hw).1.le

open Polynomial in
/-- A flare with small envelope for the entire closed disk. -/
lemma wave (hx : ‖x‖ < 1) {t} (ha : exp (-a) < t) (ht : t ≤ 1) (h : C.radius x < t) :
    ∃ (F : Polynomial (Cp p)) (b : ℝ), Flare C a x F ∧ C.envelope x b < t ∧
      ∀ z, ‖z‖ ≤ 1 → dist (F.eval z) x ≤ b := by
  obtain ⟨y,hy,hy',he,he'⟩ := find_band hx ha ht h
  obtain ⟨r,hr,h⟩ := edge he
  let F := Polynomial.C x + Polynomial.C y * X
  have hd z : dist (F.eval z) x = ‖y‖ * ‖z‖ := by simp [F,dist_eq_norm_sub,norm_mul]
  refine ⟨F,‖y‖,⟨?_,?_,?_⟩, he', fun z hz =>
    (hd z).trans_le (mul_le_of_le_one_right hy.le hz)⟩
  · simp [F]
  · rintro (_|_|n) <;> simp [F,hx,hy']
  · refine ⟨r / ‖y‖, (div_lt_one hy).mpr hr,fun z hz => h _ ?_⟩
    rw [hd]
    exact ⟨(div_lt_iff₀' hy).mp hz.1, mul_lt_of_lt_one_right hy hz.2⟩

lemma flare (ha : 0 < a) (hx : C.At x) : ∃ F, Flare C a x F := by
  have hx' : C.radius x < 1 := by
    rw [hx.radius_eq,exp_lt_one_iff,neg_lt_zero]; exact hx.span_pos
  obtain ⟨F,_,hf,_⟩ := wave hx.small (exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)) le_rfl hx'
  exact ⟨F,hf⟩

lemma envelope_lower {i} (h : C.Near x i) (b : ℝ) :
    b * exp (-C.span (C.root i)) ≤ C.envelope x b := by
  classical
  rw [span,←C.tips.add_sum_erase _ h.mem,depths_root,zero_add,←Finset.sum_neg_distrib,exp_sum,
    envelope,←C.tips.mul_prod_erase _ h.mem]
  apply mul_le_mul (le_max_left ..) _ (Finset.prod_nonneg fun _ _ => (exp_pos _).le)
    (dist_nonneg.trans (le_max_right ..))
  refine Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun j hj => ?_
  obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
  have hp : 0 < dist (C.root i) (C.root j) :=
    dist_pos.mpr fun he => hne.symm (C.distinct h.mem hj he)
  rw [depths_eq hj,neg_neg,exp_log hp]
  refine (dist_triangle_max _ x _).trans ((max_le ?_ le_rfl).trans (le_max_right ..))
  rw [dist_comm]; exact h.le hj

lemma Light.flare {i} (hl : C.Light τ) (ha : 2*τ < a) (hx : C.At x) (hi : C.Near x i)
    (hd : 2*τ < C.span x) :
    ∃ F, Flare C a x F ∧ ∀ z, ‖z‖ ≤ 1 → C.Late (F.eval z) i := by
  have hx' : C.radius x < exp (-(2*τ)) := by
    rw [hx.radius_eq,exp_lt_exp]; exact neg_lt_neg hd
  obtain ⟨F,b,hf,hb,h⟩ := wave hx.small (exp_lt_exp.mpr (neg_lt_neg ha))
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by norm_num) hl.nonneg))) hx'
  have hb' : b < exp (-τ) := by
    apply lt_of_mul_lt_mul_right _ (exp_pos (-C.span (C.root i))).le
    refine (envelope_lower hi b).trans_lt (hb.trans_le ?_)
    rw [←exp_add,exp_le_exp]
    linarith only [hl _ hi.mem]
  exact ⟨F,hf,fun z hz => hl.late hi.mem <| (dist_triangle_max _ x _).trans_lt
    (max_lt ((h z hz).trans_lt hb') (hl.close hx hi hd))⟩

end Crown

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
