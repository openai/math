module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Returns
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations


namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

variable {σ T : Type} [CommRing T]

open MvPolynomial in
public lemma sheetDegree_change {E : Type} [Field E] [Algebra E T]
    (x y : σ → T) (c : σ → E) (d : E) (hd : d ≠ 0)
    (h : ∀ i, x i = algebraMap E T (c i) + d • y i) :
    sheetDegree E x = sheetDegree E y := by
  let f := aeval (R := E) fun i => C (c i) + d • X i
  let g := aeval (R := E) fun i => d⁻¹ • (X i - C (c i))
  let e := AlgEquiv.ofAlgHom f g (by ext; simp [f,g,hd]) (by ext; simp [f,g,hd])
  have : (aeval y).comp f = aeval x := by ext; simp [f,h]
  unfold sheetDegree
  exact @Algebra.finrank_eq_of_equiv_equiv _ _ _ _
    (aeval (R := E) x).toAlgebra _ _ _ _ (aeval (R := E) y).toAlgebra e.toRingEquiv (RingEquiv.refl T)
    (congrArg AlgHom.toRingHom this)

open Arith

variable [Fintype σ] {q H r r' : ℝ} {U : Set (σ → ℂ)}

/-- Paying for a change of coordinates to the unit disk. -/
public lemma Gaussian.cost {z : σ → ℂ} {d : ℝ} (hd : 0 < d)
    (hz : Gaussian q z d) {E : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ E] (hE : Complex.I ∈ E) :
    ∃ (mz : ∀ i, z i ∈ E) (md : (d : ℂ) ∈ E),
      let c : σ → E := fun i => ⟨_, mz i⟩
      let b : E := ⟨_, md⟩
      b ≠ 0 ∧ ∀ (D : Type) [Field D] [NumberField D] (f : E →+* D)
        (x : σ → D) (H : ℝ), 1 + affineHeight x ≤ H →
        1 + affineHeight ((f ∘ c) + (fun _ => f b) * x) ≤
          H + Real.log 2 + (Fintype.card σ + 1 : ℝ) * q := by
  have hmem i : z i ∈ E := (IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr hE)) (hz.center_mem i)
  let c (i) : E := ⟨z i, hmem i⟩
  have md : (d : ℂ) ∈ E := by
    obtain ⟨a,rfl⟩ := hz.rational
    push_cast
    exact E.algebraMap_mem a
  let b : E := ⟨_, md⟩
  have ne : b ≠ 0 := fun e =>
    Complex.ofReal_ne_zero.mpr hd.ne' (congrArg Subtype.val e)
  have : NumberField E := {}
  refine ⟨hmem, md, ne, ?_⟩
  have hc (i) : height (c i) ≤ q := by
    rw [← height_map (algebraMap E ℂ)]
    exact hz.center_height i
  have hb : height b ≤ q := by
    rw [← height_map (algebraMap E ℂ)]
    exact hz.radius_height
  intro D _ _ f x H hx
  have low : affineHeight (f ∘ c) ≤ Fintype.card σ * q := by
    refine (affineHeight_le_sum _).trans ((Finset.sum_le_sum
      (g := fun _ => q) (fun i _ => ?_)).trans (by simp))
    rw [Function.comp_apply, height_map]
    exact hc i
  have low' : affineHeight (fun _ : σ => f b) ≤ q :=
    (affineHeight_const_le _).trans ((height_map f b).trans_le hb)
  have hu := affineHeight_mul_le (Set.finite_range (fun _ : σ => f b))
    (Set.finite_range x)
  have hv := affineHeight_add_le (Set.finite_range (f ∘ c))
    (Set.finite_range ((fun _ => f b) * x))
  exact (add_le_add le_rfl (hv.trans (add_le_add le_rfl
    (add_le_add low (hu.trans (add_le_add low' le_rfl)))))).trans (by linarith only [hx])

/-- Local hypothesis for harvesting a return (in `Net`).
Like `Prescribed` with avoidance. -/
@[expose] public def OnSpot (E : IntermediateField ℚ ℂ) [Algebra E T]
    (disk : Set (σ → ℂ)) (x : σ → T) (M r : ℝ) (f : T) : Prop :=
  ∀ L : Finset (OnDisk E disk x),
    ∃ s : Sample E T, s.point f ≠ 0 ∧ 1 + affineHeight (s.point ∘ x) ≤ M ∧
      ∀ t ∈ L, r / sheetDegree E x ≤
        ((s.packet (algebraMap E ℂ) t.image).ncard : ℝ) / Module.finrank E s.L

/-- Like Packets, just for the structural complex embedding. -/
@[expose] public def Reaches (U : Set (σ → ℂ)) (M r : ℝ) : Prop :=
  ∀ (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E], Complex.I ∈ E →
  ∀ (T : Type) [CommRing T] [IsDomain T] [Algebra E T] [Algebra.FiniteType E T]
    (x : σ → T), 0 < sheetDegree E x →
    ∀ f : T, f ≠ 0 →
      ∃ s : Sample E T, s.point f ≠ 0 ∧ 1 + affineHeight (s.point ∘ x) ≤ M ∧
        ∀ S : Set (T →+* ℂ), Requests U x (algebraMap E ℂ) S →
          r / sheetDegree E x ≤
            ((s.packet (algebraMap E ℂ) S).ncard : ℝ) / Module.finrank E s.L

omit [Fintype σ] in
public lemma Packets.reaches (hp : Packets U H r) : Reaches U H r := by
  intro E _ _ T _ _ _ _ x hx f hf
  have : NumberField E := {}
  obtain ⟨s,hg,h⟩ := hp E T x hx f hf
  exact ⟨s,h,hg.height,hg.count _⟩

public lemma Reaches.onSpot (hp : Reaches U H r)
    (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] (hE : Complex.I ∈ E)
    [IsDomain T] [Algebra E T] [Algebra.Smooth E T]
    (x : σ → T) (hx : 0 < sheetDegree E x) (f : T) (hf : f ≠ 0) :
    OnSpot E U x H r f := by
  intro _
  obtain ⟨s,h,height,count⟩ := hp E hE T x hx f hf
  refine ⟨s, h, height, fun t _ => count _ ?_⟩
  intro v _ hv
  exact ⟨_, ⟨_,hv,rfl⟩, (t.pt _).comp_algebraMap, t.points _ hv⟩

private lemma Reaches.prescribed (hp : Reaches U H r) (hle : r' ≤ r) : Prescribed U H r' := by
  intro E _ hE T _ _ _ _ x hx L
  obtain ⟨s,-,height,count⟩ := hp.onSpot E hE x hx 1 one_ne_zero L
  refine ⟨s,height,fun t ht =>
    (div_le_div_of_nonneg_right hle (by positivity)).trans (count t ht)⟩

public lemma Packets.prescribed (hp : Packets U H r) (hle : r' ≤ r) : Prescribed U H r' :=
  hp.reaches.prescribed hle

public lemma Gaussian.reaches
    {z : σ → ℂ} {d : ℝ} (hd : 0 < d)
    (hz : Gaussian q z d) (hp : Packets (Metric.ball (0 : σ → ℂ) 1) H r) :
    Reaches (Metric.ball z d) (H + Real.log 2 + (Fintype.card σ + 1 : ℝ) * q) r := by
  intro E _ hE T _ _ _ _ x hx f hf
  obtain ⟨hmem,md,ne,cost⟩ := hz.cost hd hE
  let c (i) : E := ⟨z i, hmem i⟩
  let b : E := ⟨_, md⟩
  change b ≠ 0 at ne
  let y (i) := b⁻¹ • (x i - algebraMap E T (c i))
  have ex (i) : x i = algebraMap E T (c i) + b • y i := by simp [y, ne]
  have ed := sheetDegree_change x y c b ne ex
  have : NumberField E := {}
  obtain ⟨s,hg,avoid⟩ := hp E T y (ed ▸ hx) f hf
  refine ⟨s, avoid, ?_, fun S request => ?_⟩
  · have eq : s.point ∘ x =
        (algebraMap E s.L ∘ c) + (fun _ => algebraMap E s.L b) * (s.point ∘ y) := by
      ext i
      simp [ex, Algebra.smul_def]
    rw [eq]
    exact cost s.L (algebraMap E s.L) _ H hg.height
  · rw [ed]
    apply hg.count
    intro v hv ht
    have relation (u : T →+* ℂ) (hu : u.comp (algebraMap E T) = algebraMap E ℂ) :
        u ∘ x - z = (d : ℂ) • (u ∘ y) := by
      ext i
      have mu (a : E) : u (algebraMap E T a) = a := DFunLike.congr_fun hu a
      simp [ex, Algebra.smul_def, mu, c, b]
    have hvz : v ∘ x ∈ Metric.ball z d := by
      rw [Metric.mem_ball, dist_zero_right] at ht
      rw [Metric.mem_ball, dist_eq_norm, relation v hv, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg hd.le]
      exact mul_lt_of_lt_one_right hd ht
    obtain ⟨u, hu, huE, hux⟩ := request v hv hvz
    refine ⟨u, hu, huE, ?_⟩
    apply smul_right_injective _ (Complex.ofReal_ne_zero.mpr hd.ne')
    dsimp only
    rw [← relation u huE, ← relation v hv, hux]

public lemma Gaussian.prescribed {z : σ → ℂ} {d : ℝ} (hd : 0 < d)
    (hz : Gaussian q z d) (hp : Packets (Metric.ball (0 : σ → ℂ) 1) H r) :
    Prescribed (Metric.ball z d) (H + Real.log 2 + (Fintype.card σ + 1 : ℝ) * q) r :=
  (hz.reaches hd hp).prescribed le_rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
