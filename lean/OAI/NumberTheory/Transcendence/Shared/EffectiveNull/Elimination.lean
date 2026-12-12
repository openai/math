module

public import OAI.NumberTheory.Transcendence.Shared.EffectiveNull.Certificate
public import OAI.NumberTheory.Transcendence.Shared.Rank
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support

/-!
# Existential elimination with degree bounds

Over an algebraically closed field, for finitely many polynomial equations
in n variables of degree ≤ D whose coefficients vary polynomially of degree
≤ d in auxiliary coordinates, existence of a solution can be decided by
zero tests in those coordinates of degrees

  ≤ ((2D)^(4(n+2)) + D + 1)^n * d

(D ≥ 3). This is immediate from the effective weak Nullstellensatz, phrased
as a Macaulay row span membership test, using rank via minors.

We package this also to bound complexity of polynomial images of affine sets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.EffectiveNull

open Set MvPolynomial

variable {K X Y ι κ : Type*} [Field K]

/-! ## Polynomial degree in coordinates -/

/-- Polynomial functions up to given degree. -/
def piece (c : X → ι → K) (d : ℕ) : Submodule K (X → K) :=
  (restrictTotalDegree _ _ d).map (aeval (R := K) (Function.swap c)).toLinearMap

def DegreeLE (c : X → ι → K) (d : ℕ) (f : X → K) : Prop := f ∈ piece c d

variable {c : X → ι → K} {d e : ℕ}

instance finite_piece (c : X → ι → K) (d) [Finite ι] :
    Module.Finite K (piece c d) :=
  Module.Finite.map ..

section

variable {f g : X → K}

lemma degreeLE_iff :
    DegreeLE c d f ↔ ∃ p : MvPolynomial ι K, p.totalDegree ≤ d ∧
      ∀ x, aeval (c x) p = f x := by
  rw [DegreeLE, piece, Submodule.mem_map]
  refine exists_congr fun p => and_congr (mem_restrictTotalDegree ..) ?_
  rw [funext_iff]
  exact forall_congr' fun x => iff_of_eq (congrArg (· = f x)
    (comp_aeval_apply (Function.swap c) (Pi.evalAlgHom K (fun _ => K) x) p))

lemma degreeLE_aeval {p : MvPolynomial ι K} (hp : p.totalDegree ≤ d) :
    DegreeLE c d (fun x => aeval (c x) p) :=
  degreeLE_iff.mpr ⟨p,hp,fun _ => rfl⟩

lemma degreeLE_const (a : K) : DegreeLE c d (fun _ => a) :=
  degreeLE_iff.mpr ⟨C a,by simp,by simp⟩

lemma degreeLE_coord (i : ι) : DegreeLE c 1 (fun x => c x i) :=
  degreeLE_iff.mpr ⟨MvPolynomial.X i,by simp,by simp⟩

namespace DegreeLE

lemma mono (hf : DegreeLE c d f) (h : d ≤ e) : DegreeLE c e f :=
  let ⟨p,hp,he⟩ := degreeLE_iff.mp hf
  degreeLE_iff.mpr ⟨p,hp.trans h,he⟩

lemma congr (hf : DegreeLE c d f) (h : ∀ x, f x = g x) :
    DegreeLE c d g :=
  funext h ▸ hf

lemma add (hf : DegreeLE c d f) (hg : DegreeLE c d g) :
    DegreeLE c d (fun x => f x + g x) := (piece c d).add_mem hf hg

lemma sub (hf : DegreeLE c d f) (hg : DegreeLE c d g) :
    DegreeLE c d (fun x => f x - g x) := (piece c d).sub_mem hf hg

lemma const_mul (a : K) (hf : DegreeLE c d f) :
    DegreeLE c d (fun x => a * f x) := (piece c d).smul_mem a hf

lemma mul_const (hf : DegreeLE c d f) (a : K) :
    DegreeLE c d (fun x => f x * a) :=
  (hf.const_mul a).congr fun _ => mul_comm ..

lemma mul (hf : DegreeLE c d f) (hg : DegreeLE c e g) :
    DegreeLE c (d+e) (fun x => f x * g x) := by
  obtain ⟨p,hp,he⟩ := degreeLE_iff.mp hf
  obtain ⟨q,hq,he'⟩ := degreeLE_iff.mp hg
  exact degreeLE_iff.mpr ⟨p*q, (totalDegree_mul ..).trans (Nat.add_le_add hp hq),
    fun _ => by rw [map_mul,he,he']⟩

lemma pow (hf : DegreeLE c d f) (n : ℕ) :
    DegreeLE c (n*d) (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using degreeLE_const (c := c) (d := 0) 1
  | succ _ ih => simpa [pow_succ, Nat.succ_mul] using ih.mul hf

lemma sum {v : X → κ → K} (h : ∀ i, DegreeLE c d (fun x => v x i))
    (s : Finset κ) :
    DegreeLE c d (fun x => ∑ i ∈ s, v x i) :=
  DegreeLE.congr ((piece c d).sum_mem (t := s) fun i _ => h i) fun _ => Finset.sum_apply ..

lemma prod {v : X → κ → K} (h : ∀ i, DegreeLE c d (fun x => v x i))
    (s : Finset κ) :
    DegreeLE c (s.card * d) (fun x => ∏ i ∈ s, v x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using degreeLE_const (c := c) (d := 0) 1
  | @insert i s hi ih =>
    simpa [hi,Nat.succ_mul,add_comm] using (h i).mul ih

lemma eval {v : X → κ → K} (h : ∀ i, DegreeLE c d (fun x => v x i))
    {p : MvPolynomial κ K} (hp : p.totalDegree ≤ e) :
    DegreeLE c (e*d) (fun x => aeval (v x) p) := by
  choose q hq he using fun i => degreeLE_iff.mp (h i)
  exact degreeLE_iff.mpr ⟨bind₁ q p,
    (totalDegree_bind₁_le hq p).trans (Nat.mul_le_mul_right _ hp),
    fun x => (comp_aeval_apply q (aeval (c x)) p).trans
      (congrArg (fun z => aeval z p) (funext fun i => he i x))⟩

lemma comp {b : Y → κ → K} (hf : DegreeLE c d f) {u : Y → X}
    (hu : ∀ i, DegreeLE b e (fun y => c (u y) i)) :
    DegreeLE b (d*e) (fun y => f (u y)) :=
  let ⟨_,hp,h⟩ := degreeLE_iff.mp hf
  (DegreeLE.eval hu hp).congr fun y => h (u y)

lemma comp_one {b : Y → κ → K} (hf : DegreeLE c d f) {u : Y → X}
    (hu : ∀ i, DegreeLE b 1 (fun y => c (u y) i)) :
    DegreeLE b d (fun y => f (u y)) :=
  (hf.comp hu).mono (mul_one _).le

lemma det {A : X → Matrix κ κ K} [Fintype κ] [DecidableEq κ]
    (h : ∀ i j, DegreeLE c d (fun x => A x i j)) :
    DegreeLE c (Fintype.card κ * d) (fun x => (A x).det) := by
  simp_rw [Matrix.det_apply', ← Finset.card_univ]
  exact DegreeLE.sum (fun σ => DegreeLE.const_mul _ (DegreeLE.prod (fun _ => h _ _) _)) _

end DegreeLE
end

/-! ## Determined by zero tests -/

variable {α β γ : Sort*}

/-- A function determined by finitely many polynomial zero tests
of a given degree. -/
def ByTests (c : X → ι → K) (d : ℕ) (f : X → α) : Prop :=
  ∃ s : Set (X → K), s.Finite ∧ (∀ p ∈ s, DegreeLE c d p) ∧
    ∀ x y, (∀ p ∈ s, p x = 0 ↔ p y = 0) → f x = f y

namespace ByTests

variable {f : X → α} {g : X → β}

lemma of_family [Finite κ] (v : X → κ → K)
    (hv : ∀ i, DegreeLE c d (fun x => v x i))
    (h : ∀ x y, (∀ i, v x i = 0 ↔ v y i = 0) → f x = f y) :
    ByTests c d f :=
  ⟨_,finite_range _,forall_mem_range.mpr hv,fun x y hg => h x y fun i => hg _ (mem_range_self i)⟩

lemma mono (hf : ByTests c d f) (h : d ≤ e) : ByTests c e f :=
  let ⟨s,hs,hd,he⟩ := hf
  ⟨s,hs,fun p hp => (hd p hp).mono h,he⟩

lemma imp (hf : ByTests c d f) (h : ∀ x y, f x = f y → g x = g y) : ByTests c d g :=
  let ⟨s,hs,hd,he⟩ := hf
  ⟨s,hs,hd,fun x y hp => h x y (he x y hp)⟩

lemma imp₂ (hf : ByTests c d f) (hg : ByTests c d g)
    {u : X → γ} (h : ∀ x y, f x = f y → g x = g y → u x = u y) :
    ByTests c d u :=
  let ⟨s,hs,hd,he⟩ := hf
  let ⟨t,ht,hd',he'⟩ := hg
  ⟨s ∪ t,hs.union ht,fun _ hp => hp.elim (hd _) (hd' _),
    fun x y hp => h x y (he x y fun _ hj => hp _ (.inl hj))
      (he' x y fun _ hj => hp _ (.inr hj))⟩

lemma congr {f' : X → α} (hf : ByTests c d f) (h : ∀ x, f x = f' x) :
    ByTests c d f' := funext h ▸ hf

lemma comp {b : Y → κ → K} (hf : ByTests c d f) {u : Y → X}
    (hu : ∀ i, DegreeLE b e (fun y => c (u y) i)) :
    ByTests b (d*e) (fun y => f (u y)) :=
  let ⟨s,hs,hd,he⟩ := hf
  ⟨(· ∘ u) '' s,hs.image (· ∘ u),forall_mem_image.mpr fun _ hp => (hd _ hp).comp hu,
    fun _ _ h => he _ _ (forall_mem_image.mp h)⟩

end ByTests

/-! ## Rank -/

open Matrix

section

variable {m n : Type*} [Fintype m] [Fintype n]

lemma byTests_rank (A : X → Matrix m n K)
    (h : ∀ i j, DegreeLE c d (fun x => A x i j)) :
    ByTests c (Fintype.card n * d) (fun x => (A x).rank) := by
  let τ := Σ r : Fin (Fintype.card n+1), (Fin r.val → m) × (Fin r.val → n)
  have : Finite τ := by unfold τ; infer_instance
  refine ByTests.of_family
    (fun x (i : τ) => ((A x).submatrix i.2.1 i.2.2).det)
    (fun i => (DegreeLE.det (fun _ _ => h _ _)).mono
      (Nat.mul_le_mul_right _ (by rw [Fintype.card_fin]; exact Nat.le_of_lt_succ i.1.isLt))) ?_
  intro x y he
  apply eq_of_forall_le_iff
  intro r
  by_cases hr : r ≤ Fintype.card n
  · rw [le_rank_iff_minor, le_rank_iff_minor]
    exact exists_congr fun a => exists_congr fun b =>
      not_congr (he ⟨⟨r,Nat.lt_succ_of_le hr⟩,a,b⟩)
  · exact iff_of_false (fun h => hr (h.trans (rank_le_card_width _)))
      (fun h => hr (h.trans (rank_le_card_width _)))

lemma byTests_rowSpan (A : X → Matrix m n K) (v : X → n → K)
    (h : ∀ i j, DegreeLE c d (fun x => A x i j))
    (hv : ∀ i, DegreeLE c d (fun x => v x i)) :
    ByTests c (Fintype.card n * d) (fun x => v x ∈ Submodule.span K (range (A x).row)) := by
  let B x := ((replicateCol Unit (v x)).fromCols (A x)ᵀ).transpose
  have hB : ∀ i j, DegreeLE c d (fun x => B x i j) := by
    rintro (_|_) _
    · exact hv _
    · exact h _ _
  have hm x : v x ∈ Submodule.span K (range (A x).row) ↔ (B x).rank ≤ (A x).rank := by
    rw [← rank_transpose (A x)]
    unfold B
    rw [rank_transpose, ← range_le_iff_rank, range_mulVecLin, range_mulVecLin,
      Submodule.span_le, range_subset_iff, Unique.forall_iff]
    rfl
  exact (byTests_rank A h).imp₂ (byTests_rank B hB) fun x y ha hb =>
    propext (by rw [hm x,hm y,ha,hb])

end

/-! ## Existence -/

open RadicalCertificate

section

/-- Degree cost to eliminate n variables at degree D. -/
def eliminationBound (n D : ℕ) : ℕ :=
  (weakBound n D + D + 1)^n

lemma eliminationBound_mono {n m D E : ℕ} (hn : n ≤ m) (hD : D ≤ E) (hE : 1 ≤ D) :
    eliminationBound n D ≤ eliminationBound m E := by
  unfold eliminationBound weakBound
  gcongr <;> omega

variable [IsAlgClosed K] {D n : ℕ} {I : Type*} [Fintype I]

lemma byTests_exists (hD : 3 ≤ D)
    (F : X → I → MvPolynomial (Fin n) K)
    (hF : ∀ x i, (F x i).totalDegree ≤ D)
    (hc : ∀ i j, DegreeLE c d (fun x => (F x i).coeff j)) :
    ByTests c (eliminationBound n D * d) (fun x => ∃ y, ∀ i, eval y (F x i) = 0) := by
  let A x := macaulayMatrix (F x) (weakBound n D) (weakBound n D + D)
  have hA : ∀ i j, DegreeLE c d (fun x => A x i j) := by
    intro i j
    simp_rw [A,macaulayMatrix_apply]
    split_ifs
    · exact hc _ _
    · exact degreeLE_const 0
  exact ((byTests_rowSpan A (fun _ => coefficientRow _ 1) hA (fun _ => degreeLE_const _)).mono
    (Nat.mul_le_mul_right _ (card_boundedMonomial_le ..))).imp fun x y h =>
      propext <| (exists_zero_iff hD _ (hF x)).trans
        ((not_congr (iff_of_eq h)).trans (exists_zero_iff hD _ (hF y)).symm)

lemma byTests_image_fin (hD : 3 ≤ D)
    {b : Y → Fin n → K} {eqns : I → MvPolynomial (Fin n) K}
    (hb : ∀ z, z ∈ range b ↔ ∀ i, eval z (eqns i) = 0)
    (he : ∀ i, (eqns i).totalDegree ≤ D)
    [Fintype ι] {v : Y → ι → K}
    (hv : ∀ i, DegreeLE b D (fun y => v y i)) :
    ByTests c (eliminationBound n D) (fun x => c x ∈ range v) := by
  choose p hd hp using fun i => degreeLE_iff.mp (hv i)
  let F (x : X) := Sum.elim eqns (fun i => p i - C (c x i))
  have hF : ∀ x i, (F x i).totalDegree ≤ D := by
    rintro x (i|i)
    · exact he i
    · exact (totalDegree_sub ..).trans (max_le (hd i) (by simp))
  have hc : ∀ i j, DegreeLE c 1 (fun x => (F x i).coeff j) := by
    classical
    rintro (i|i) j
    · exact degreeLE_const ((eqns i).coeff j)
    · simp_rw [F,Sum.elim_inr,coeff_sub,coeff_C]
      split_ifs
      · exact (degreeLE_const _).sub (degreeLE_coord i)
      · exact degreeLE_const _
  refine ((byTests_exists hD F hF hc).mono (mul_one _).le).congr fun x => ?_
  simp only [Sum.forall, F, Sum.elim_inl, Sum.elim_inr, ← hb, map_sub, eval_C, sub_eq_zero,
    exists_range_iff]
  simp_rw [← aeval_eq_eval, hp]
  simp only [mem_range, _root_.funext_iff]

/-- Image complexity via ambient coordinates. -/
lemma byTests_image (hD : 3 ≤ D)
    [Fintype κ] {b : Y → κ → K} {eqns : I → (κ → K) → K}
    (hb : ∀ z, z ∈ range b ↔ ∀ i, eqns i z = 0)
    (he : ∀ i, DegreeLE id D (eqns i))
    [Fintype ι] {v : Y → ι → K}
    (hv : ∀ i, DegreeLE b D (fun y => v y i)) :
    ByTests c (eliminationBound (Fintype.card κ) D) (fun x => c x ∈ range v) := by
  let e := Fintype.equivFin κ
  let b' y := b y ∘ ⇑e.symm
  have he' i : DegreeLE id D (fun z => eqns i (z ∘ e)) :=
    (he i).comp_one (fun _ => degreeLE_coord _)
  choose p hd hp using fun i => degreeLE_iff.mp (he' i)
  apply byTests_image_fin hD (b := b') _ hd
  · intro i
    exact (hv i).comp_one (u := id) fun j =>
      (degreeLE_coord (c := b') (e j)).congr (by simp [b'])
  · intro z
    simp only [id_eq] at hp
    simp only [← aeval_eq_eval, hp, ← hb, mem_range]
    refine exists_congr fun y => ?_
    rw [_root_.funext_iff, ← e.forall_congr_right, _root_.funext_iff]
    simp only [b', Function.comp_apply, Equiv.symm_apply_apply]

end

/-! ## From tests to equations -/

/-- Cut out by equations of degree at most d. -/
def CutOut (c : X → ι → K) (d : ℕ) (s : Set X) : Prop :=
  ∀ x, (∀ f, DegreeLE c d f → (∀ y ∈ s, f y = 0) → f x = 0) → x ∈ s

namespace CutOut

variable {s : Set X}

lemma mono (hs : CutOut c d s) (h : d ≤ e) : CutOut c e s :=
  fun x hx => hs x (fun f hf => hx f (hf.mono h))

lemma mem_iff (hs : CutOut c d s) (x : X) :
    x ∈ s ↔ ∀ p : MvPolynomial ι K, p.totalDegree ≤ d →
      (∀ y ∈ s, aeval (c y) p = 0) → aeval (c x) p = 0 := by
  refine ⟨fun hx _ _ h => h x hx, fun h => hs x fun f hf h0 => ?_⟩
  obtain ⟨p,hp,he⟩ := degreeLE_iff.mp hf
  exact (he x).symm.trans (h p hp (fun y hy => (he y).trans (h0 y hy)))

lemma exists_sep (hs : CutOut c d s) {x} (hx : x ∉ s) :
    ∃ f, DegreeLE c d f ∧ (∀ y ∈ s, f y = 0) ∧ f x ≠ 0 := by
  by_contra! h
  exact hx (hs x h)

lemma iUnion {τ : Type*} [Fintype τ] {v : τ → Set X}
    (hv : ∀ i, CutOut c d (v i)) :
    CutOut c (Fintype.card τ * d) (⋃ i, v i) := by
  intro x hx
  by_contra! h
  rw [mem_iUnion, not_exists] at h
  choose f hf h0 hn using fun i => (hv i).exists_sep (h i)
  refine Finset.prod_ne_zero_iff.mpr (fun i _ => hn i) (hx _
    (DegreeLE.prod hf Finset.univ) ?_)
  intro y hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hy
  exact Finset.prod_eq_zero (Finset.mem_univ i) (h0 i y hi)

lemma preimage {b : Y → κ → K} (hs : CutOut c d s) {u : Y → X}
    (hu : ∀ i, DegreeLE b e (fun y => c (u y) i)) :
    CutOut b (d*e) (u ⁻¹' s) :=
  fun _ hx => hs _ (fun _ hf h0 => hx _ (hf.comp hu) fun _ hy => h0 _ hy)

lemma preimage_one {b : Y → κ → K} (hs : CutOut c d s) {u : Y → X}
    (hu : ∀ i, DegreeLE b 1 (fun y => c (u y) i)) :
    CutOut b d (u ⁻¹' s) :=
  (hs.preimage hu).mono (mul_one _).le

end CutOut

/--
In an irreducible subgroup, Boolean tests suffice for being cut out by
equations in the same degree.

Indeed, if x satisfies all the equations, the vanishing tests on the
whole cosets G and xG agree by translation and inversion being linear in
the coordinates. Thus a generic point of xG passes the membership test.

Here irreducibility is only needed to find points simultaneously generic
for finitely many equations.
-/
lemma ByTests.cutOut_subgroup [Group X] {G : Subgroup X}
    (h : ByTests c d (fun x => x ∈ G))
    (hl : ∀ a i, DegreeLE c 1 (fun x => c (a * x) i))
    (hr : ∀ a i, DegreeLE c 1 (fun x => c (x * a) i))
    (hi : ∀ i, DegreeLE c 1 (fun x => c x⁻¹ i))
    (hgen : ∀ s : Set (X → K), s.Finite → (∀ f ∈ s, DegreeLE c d f) →
      ∃ x ∈ G, ∀ f ∈ s, f x = 0 → ∀ y ∈ G, f y = 0) :
    CutOut c d G := by
  intro x hx
  obtain ⟨s,hs,hf,he⟩ := h
  obtain ⟨y,hy,hyg⟩ := hgen s hs hf
  obtain ⟨z,hz,hzg⟩ := hgen _ (hs.image fun f a => f (x * a))
    (forall_mem_image.mpr fun f ht => (hf f ht).comp_one (hl x))
  suffices ∀ f ∈ s, f y = 0 ↔ f (x * z) = 0 from
    (G.mul_mem_cancel_right hz).mp ((he _ _ this).mp hy)
  intro f ht
  constructor
  · intro eq
    exact hx _ ((hf f ht).comp_one (hr z)) fun _ hu => hyg f ht eq _ (G.mul_mem hu hz)
  · intro eq
    rw [← mul_inv_cancel_left x y]
    exact hx _ ((((hf f ht).comp_one (hl x)).comp_one (hr y)).comp_one hi) fun _ hu =>
      hzg _ (mem_image_of_mem _ ht) eq _ (G.mul_mem (G.inv_mem hu) hy)

end OAI.NumberTheory.Transcendence.EffectiveNull
