module

public import OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Schedule
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import OAI.NumberTheory.Langlands.WDSize

/-!
# Sharp remainder counts (Paper 7, remainders-jordan)

`sharp` is rec:sharp; `sharpSingle` is rec:single.
This file is independent of WD and geometric applications.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits

open ArithmeticGeometry.Langlands

open _root_.NumberField Module

open Polynomial Filter Topology

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {c : Codec E K} {R : ℝ}

namespace Schedule

variable (p : Schedule c R) (r : Digits c)
  (P : (integers K)[X])

def tailAt (n : ℕ) (z : integers K) : Word K n :=
  Word.mk n z - c.red n (r.rep (Word.mk (p.d n) z))

def testAt (n m : ℕ) (x : Fin m → Word K (p.b n)) :=
  p.tailAt r n (∑ i, (X ^ p.j n %ₘ P).coeff i.val * c.int (r.rep (x i)))

def oneAt (n : ℕ) (x : Word K (p.b n)) :=
  p.tailAt r n ((X ^ p.j n %ₘ P).coeff (P.natDegree - 1) * c.int (r.rep x))

/-- |C_n|. -/
def full (n : ℕ) := (Set.range (p.testAt r P n P.natDegree)).ncard

/-- |B_n|. -/
def single (n : ℕ) := (Set.range (p.oneAt r P n)).ncard

lemma full_codec (n : ℕ) :
    p.full (codecDigits c) P n = count c P n (p.b n) (p.d n) (p.j n) := rfl

lemma full_pos (n : ℕ) : 0 < p.full r P n :=
  (Set.ncard_pos (Set.finite_range _)).mpr (Set.range_nonempty _)

lemma single_pos (n : ℕ) : 0 < p.single r P n :=
  (Set.ncard_pos (Set.finite_range _)).mpr (Set.range_nonempty _)

set_option backward.isDefEq.respectTransparency.types false in
private lemma run_tail {I : Type} [Fintype I] (a : ℕ → I → 𝓞 E) (n)
    (x : I → Word K (p.b n)) :
    (p.box r a n).run n x =
      p.tailAt r n (∑ i, c.int (a (p.j n) i) * c.int (r.rep (x i))) := by
  rw [Box.run, Box.hi, map_sub, Box.lo]
  have e : c.int ((p.box r a n).form x) = ∑ i, c.int (a (p.j n) i) * c.int (r.rep (x i)) := by
    simp [Box.form, box]
  rw [← e]
  rfl

end Schedule

variable (p : Schedule c R) (r : Digits c)
variable {P : (𝓞 E)[X]}

omit [NumberField E] in
private lemma rem_emb (hp : P.Monic) {L : Type} [CommRing L]
    (f : 𝓞 E →+* L) (j k : ℕ) :
    f ((X ^ j %ₘ P).coeff k) = (X ^ j %ₘ P.map f).coeff k := by
  rw [← coeff_map, map_modByMonic _ hp, Polynomial.map_pow, map_X]

private def allCoeffs (P : (𝓞 E)[X]) (j : ℕ) (i : Fin P.natDegree) :=
  (X ^ j %ₘ P).coeff i.val

private def topCoeff (P : (𝓞 E)[X]) (j : ℕ) (_ : Unit) :=
  (X ^ j %ₘ P).coeff (P.natDegree - 1)

private lemma full_box (hp : P.Monic) :
    p.full r (P.map c.int) = fun n => (p.box r (allCoeffs P) n).count n := by
  funext n
  rw [Schedule.full, hp.natDegree_map, Box.count]
  refine congrArg (fun f => (Set.range f).ncard) (funext (fun x => ?_))
  rw [Schedule.testAt, Schedule.run_tail]
  simp only [allCoeffs, rem_emb hp]

private lemma single_box (hp : P.Monic) :
    p.single r (P.map c.int) = fun n => (p.box r (topCoeff P) n).count n := by
  funext n
  have e (x) : (p.box r (topCoeff P) n).run n x = p.oneAt r (P.map c.int) n (x ()) := by
    erw [Schedule.run_tail, Fintype.sum_unique, topCoeff, rem_emb hp,
      Schedule.oneAt, hp.natDegree_map]
  rw [Schedule.single, Box.count]
  apply congrArg
  exact Set.Subset.antisymm
    (by rintro _ ⟨x, rfl⟩; exact ⟨fun _ => x, e _⟩)
    (by rintro _ ⟨x, rfl⟩; exact ⟨_, (e _).symm⟩)

def exponent (P : (𝓞 E)[X]) (R : ℝ) (σ : E →+* ℂ) :=
  excess (P.map (Box.atEmb σ)) (rim R)

omit [NumberField E] in
private lemma disk (hp : P.Monic) (hr : InDisk P R) (h : 0 < R) (σ : E →+* ℂ) :
    Disk (P.map (Box.atEmb σ)) R :=
  ⟨hp.map _, h, fun z hz => hr σ z (mem_roots'.mp hz).2⟩

private lemma max_all [Nonempty (Fin P.natDegree)] (hp : P.Monic) (σ n) :
    (p.box r (allCoeffs P) n).maximum σ =
      ‖cols (P.map (Box.atEmb σ)) (X ^ p.j n %ₘ P.map (Box.atEmb σ))‖ := by
  let x := p.box r (allCoeffs P) n
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ => ?_
    change ‖Box.atEmb σ ((X ^ p.j n %ₘ P).coeff i.val)‖ ≤ _
    rw [rem_emb hp]
    exact norm_le_pi_norm (cols _ _) ⟨i.val, by rw [hp.natDegree_map]; exact i.isLt⟩
  · have h0 : 0 ≤ x.maximum σ := (norm_nonneg _).trans (x.maximum_le σ (Classical.ofNonempty))
    rw [pi_norm_le_iff_of_nonneg h0]
    intro i
    rw [cols, ← rem_emb hp]
    exact x.maximum_le σ ⟨i.val, (lt_of_lt_of_eq i.isLt (hp.natDegree_map _))⟩

private lemma max_top (hp : P.Monic) (σ n) :
    (p.box r (topCoeff P) n).maximum σ =
      ‖(X ^ p.j n %ₘ P.map (Box.atEmb σ)).coeff (P.natDegree - 1)‖ := by
  simp [Box.maximum, Schedule.box, topCoeff, rem_emb hp]

private lemma upper_top (hp : P.Monic) (deg : 0 < P.natDegree) (hr : InDisk P R) :
    p.MaxUpper r (topCoeff P) (exponent P R) := by
  intro σ
  obtain ⟨C, h, bound⟩ := (disk hp hr p.posR σ).upper
  refine ⟨C, h, ?_⟩
  filter_upwards [p.top.eventually bound] with n hn
  rw [max_top _ _ hp]
  refine le_trans ?_ hn
  exact norm_le_pi_norm (cols _ _) ⟨P.natDegree - 1, by rw [hp.natDegree_map]; omega⟩

/-- Sharp remainder counts. Since j(n) = ⌊cn⌋ and c>0, we express
growth using n. -/
theorem sharp (hp : P.Monic) (deg : 0 < P.natDegree) (hr : InDisk P R) :
    let m := ∑ σ, exponent P R σ
    (Lower (p.full r (P.map c.int)) m ∧ Upper (p.full r (P.map c.int)) m) ∧
      Upper (p.single r (P.map c.int)) m := by
  dsimp only
  rw [full_box _ _ hp, single_box _ _ hp]
  have : Nonempty (Fin P.natDegree) := ⟨⟨0, deg⟩⟩
  have u : p.MaxUpper r (allCoeffs P) (exponent P R) := by
    intro σ
    simp_rw [max_all _ _ hp]
    obtain ⟨C, h, bound⟩ := (disk hp hr p.posR σ).upper
    exact ⟨C, h, p.top.eventually bound⟩
  have l : p.MaxLower r (allCoeffs P) (exponent P R) atTop := by
    intro σ hs
    simp_rw [max_all _ _ hp]
    obtain ⟨C, h, bound⟩ := (disk hp hr p.posR σ).lower hs
    exact ⟨C, h, p.top.eventually bound⟩
  exact ⟨⟨l.lower le_rfl u, u.upper⟩, (upper_top p r hp deg hr).upper⟩

def closurepoly (P : (𝓞 E)[X]) :=
  P.map ((algebraMap E (AlgebraicClosure E)).comp (algebraMap (𝓞 E) E))

omit [NumberField E] in
lemma closurepoly_lift {L : Type} [Field L] [IsAlgClosed L]
    (P : (𝓞 E)[X]) (σ : E →+* L) :
    ∃ f : AlgebraicClosure E →+* L, (closurepoly P).map f =
      P.map (σ.comp (algebraMap (𝓞 E) E)) := by
  let := σ.toAlgebra
  let f : AlgebraicClosure E →ₐ[E] L := IsAlgClosed.lift
  refine ⟨f.toRingHom, ?_⟩
  rw [closurepoly, Polynomial.map_map]
  exact congrArg (fun g => P.map g) (RingHom.ext (fun x => f.commutes x))

/-- Roots each have a common modulus on their complex embeddings. -/
def Consistent (P : (𝓞 E)[X]) : Prop :=
  ∀ z ∈ (closurepoly P).roots, ∃ ρ, HasAllNorm z ρ

def commonExponent (P : (𝓞 E)[X]) (R : ℝ) :=
  excess (closurepoly P) (fun z => HasAllNorm z R)

lemma Consistent.rim (h : Consistent P) (f : AlgebraicClosure E →+* ℂ) :
    ∀ z ∈ (closurepoly P).roots, rim R (f z) ↔ HasAllNorm z R := by
  intro z hz
  obtain ⟨ρ, hz⟩ := h z hz
  have he := (hz.map f).norm
  exact ⟨fun e => (he.symm.trans e) ▸ hz, fun g => (g.map f).norm⟩

lemma Consistent.exponent (h : Consistent P) (R : ℝ) (σ) :
    exponent P R σ = commonExponent P R := by
  obtain ⟨f, e⟩ := closurepoly_lift P σ
  rw [HighDigits.exponent, Box.atEmb, ← e]
  exact excess_map f (IsAlgClosed.splits _) (h.rim f)

lemma Consistent.sum (h : Consistent P) (R : ℝ) :
    ∑ σ, HighDigits.exponent P R σ = finrank ℚ E * commonExponent P R := by
  simp [h.exponent, Embeddings.card]

private lemma lower_top (hp : P.Monic) (deg : 0 < P.natDegree)
    (hr : InDisk P R) (h : Consistent P) :
    ∃ shift, p.MaxLower r (topCoeff P) (exponent P R) (p.recurrent shift) := by
  by_cases pos : 0 < commonExponent P R
  swap
  · exact ⟨0, fun σ hσ => (pos (by rwa [← h.exponent R σ])).elim⟩
  obtain ⟨m, H, w⟩ := witness_exists (IsAlgClosed.splits (closurepoly P)) pos
  refine ⟨commonExponent P R + m, fun σ _ => ?_⟩
  obtain ⟨f, e⟩ := closurepoly_lift P σ
  have w' := w.map f (IsAlgClosed.splits _) (h.rim f)
  rw [e] at w'
  obtain ⟨C, hc, bound⟩ := (disk hp hr p.posR σ).lower_top
    (by rw [hp.natDegree_map]; exact deg) w'
  refine ⟨C, hc, ?_⟩
  rw [← h.exponent R σ]
  simp_rw [max_top _ _ hp]
  exact p.recur (P := fun j => C * ((j : ℝ) ^ exponent P R σ * R ^ j) ≤
    ‖(X ^ j %ₘ P.map (Box.atEmb σ)).coeff (P.natDegree - 1)‖)
    (by rw [hp.natDegree_map] at bound; exact bound)

lemma Often.frequently {P : ℕ → Prop} (h : Often P) : ∃ᶠ n in atTop, P n := by
  obtain ⟨_, h⟩ := h
  refine frequently_atTop.mpr fun n => ?_
  obtain ⟨k, a, _, hk⟩ := h n
  exact ⟨k, a, hk⟩

lemma Lower.often {f k} (h : Lower f k) : OftenLower f k := by
  obtain ⟨C, hc, h⟩ := h
  obtain ⟨a, ha⟩ := eventually_atTop.mp h
  exact ⟨C, hc, a, fun n => ⟨n+a, Nat.le_add_right .., le_rfl, ha _ (by omega)⟩⟩

def logDegree (f : ℕ → ℕ) : ℝ :=
  limsup (fun n => Real.log (f n) / Real.log n) atTop

lemma Upper.logDegree {f k} (h : Upper f k) (l : OftenLower f k) (pos : ∀ n, 0 < f n) :
    logDegree f = (k : ℝ) := by
  have lim {A : ℝ} (ha : 0 < A) :
      Tendsto (fun n : ℕ => Real.log (A * n^k) / Real.log n) atTop (𝓝 (k : ℝ)) := by
    have t := (tendsto_const_nhds.div_atTop (a := Real.log A)
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).add_const (k : ℝ)
    rw [zero_add] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have ne := (Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)).ne'
    simp only [Function.comp_apply, Real.log_mul ha.ne' (show (n : ℝ)^k ≠ 0 by positivity),
      Real.log_pow]
    field_simp
  have up {x : ℝ} (hx : k < x) : ∀ᶠ n in atTop, Real.log (f n) / Real.log n ≤ x := by
    obtain ⟨C, hc, bound⟩ := h
    filter_upwards [bound, (lim hc).eventually (ge_mem_nhds hx), eventually_gt_atTop 1]
      with n h₁ h₂ hn
    exact (div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast pos n) h₁)
      (Real.log_nonneg (by exact_mod_cast hn.le))).trans h₂
  rw [HighDigits.logDegree, limsup_eq]
  refine IsGLB.csInf_eq ⟨?_, ?_⟩ ⟨_, up (lt_add_one _)⟩
  · intro x hx
    by_contra! h
    obtain ⟨C, hc, b⟩ := l
    obtain ⟨n, hn, bx, h₁, h₂⟩ := (b.frequently.and_eventually
      (Eventually.and hx ((eventually_gt_atTop 1).and ((lim hc).eventually (lt_mem_nhds h))))).exists
    exact h₂.not_ge ((div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hn)
      (Real.log_nonneg (by exact_mod_cast h₁.le))).trans bx)
  · intro x hx
    by_contra! h
    obtain ⟨y, h₁, h₂⟩ := exists_between h
    exact h₂.not_ge (hx (up h₁))

/-- With the extra consistency hypothesis on moduli and speed at most 1,
the matching lower bound for single tails holds with bounded gaps. -/
theorem sharpSingle (hp : P.Monic) (deg : 0 < P.natDegree)
    (hr : InDisk P R) (h : Consistent P) (hs : p.speed ≤ 1) :
    let m := finrank ℚ E * commonExponent P R
    let f := p.single r (P.map c.int)
    Upper f m ∧ OftenLower f m ∧ logDegree f = m := by
  dsimp only
  rw [← h.sum R]
  have u := (sharp p r hp deg hr).2
  suffices b : OftenLower (p.single r (P.map c.int)) (∑ σ, exponent P R σ) from
    ⟨u, b, u.logDegree b (p.single_pos r _)⟩
  rw [single_box _ _ hp]
  obtain ⟨_, l⟩ := lower_top p r hp deg hr h
  obtain ⟨C, hc, bound⟩ := l.lower inf_le_left (upper_top p r hp deg hr)
  exact ⟨C, hc, p.often hs bound⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits
