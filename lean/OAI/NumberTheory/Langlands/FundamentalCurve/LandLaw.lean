module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Glint.Pulse
public import OAI.NumberTheory.Langlands.ED.Mix.HeightMixLands
public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalVerticalAPI

/-!
# Landing and pairing criteria
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ED Mix ArithmeticIntersections Arith Glint Forms Topology Filter
open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {k : Type} [Field k] [Division] [Algebra K0 k] [Points k] [Points.FramesAPI k]
  {I : Type} {U : UFrame I} {R : Arith}

/-- Every pulse lands on a firm horizontal family. -/
def LandLaw (s : k →+* R.k) (p : Passage U (fun _ => R) R) (r : Scalar R) : Prop :=
  ∀ {x : I → Glint s} {q}, Pulse U.f x q →
    ∃ A : Diagram Unit R.B, Lands p (fun i => (x i).D) A ∧ r.Horizontal A ∧
      ∀ W, Bundle.Firm (R := R) (A W) ((W.unary:ℝ)*q)

/-- Difference of landed degrees identifies the pairing. -/
def Reflections (s : k →+* R.k) (p : Passage U (fun _ => R) R) (r : Scalar R) : Prop :=
  ∀ {x y : I → Glint s} {q t}, Pulse U.f x q → Pulse U.f y t →
    ∀ {A B : Diagram Unit R.B}, Lands p (fun i => (x i).D) A →
      Lands p (fun i => (y i).D) B → r.Horizontal A → r.Horizontal B →
      ∀ {b}, Tendsto (fun i => (x i).cross (y i).toBrief) U.f (𝓝 b) →
      ⟪r.vec A 1, r.vec B 1⟫_ℝ = b

lemma reflections
    [Division.Laws] [Mix.LandsAPI] {s : k →+* R.k} [ForkLaw s]
    (p : Passage U (fun _ => R) R) {r : Scalar R} (hr : r.Valid) (h : r.IsHeight r.space) :
    Reflections s p r := by
  intro x y q t hx hy A B l m ha hb b k
  have eq (neg : Bool) :
      bdeg (A 0) * brank (B 0) + brank (A 0) * bdeg (B 0) -
        2 * ((gram A 1 1).re + (gram B 1 1).re +
          (if neg then -2 else 2) * (r.pair A B 1 1).re) =
        -(2*(q+t+(if neg then -2 else 2)*b)) := by
    obtain ⟨τ⟩ := exists_test neg
    obtain ⟨tr,td⟩ := LandsAPI.test τ hr l m ha hb
    have rk : brank (A 0) * brank (B 0) = 1 :=
      tendsto_nhds_unique tr (tendsto_const_nhds.congr' ((hx.fork_rank hy τ).mono (fun _ => Eq.symm)))
    have e := EReal.coe_eq_coe_iff.mp (tendsto_nhds_unique td (hx.fork_degree hy τ k))
    rw [bill,rk,mul_one] at e
    exact e
  have e : ⟪r.vec B 1, r.vec A 1⟫_ℂ = r.pair A B 1 1 := h.inner_vec ha hb _ _
  rw [real_inner_comm, real_inner_eq_re_inner ℂ, e]
  change (r.pair A B 1 1).re = b
  have hp := eq true
  have hm := eq false
  dsimp at hp hm
  linarith only [hp,hm]

variable [R.NeutralTensor] {P : PrimePlaces R}
  {G : Type} [Group G] [TopologicalSpace G]
  {J E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Batch of pulses realizing target real Gram functions. -/
def HasBatch (s : k →+* R.k) (m : PrimeMotion P G) (U : UFrame I)
    (v : J → TimeGroup G → E) : Prop :=
  ∃ (D : J → Raise I m false Unit) (x : J → (I → TimeGroup G) → I → Glint s),
    (∀ j W, (D j).r W = (W.unary:ℝ)*‖v j 1‖^2) ∧
    (∀ j, ∃ y : I → Glint s,
      (D j).twist = (fun i => (y i).D) ∧ Pulse U.f y (‖v j 1‖^2)) ∧
    (∀ j z, (D j).moved z = (fun i => (x j z i).D)) ∧
    (∀ j {z t}, Tendsto z U.f (𝓝 t) → Pulse U.f (x j z) (‖v j t‖^2)) ∧
    (∀ j j' {z t z' t'}, Tendsto z U.f (𝓝 t) → Tendsto z' U.f (𝓝 t') →
      Tendsto (fun i => (x j z i).cross (x j' z' i).toBrief) U.f
        (𝓝 ⟪v j t, v j' t'⟫_ℝ))

namespace HasBatch

variable [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
  [VerticalAPI] {L : ℝ} {t : Tape P L} {l : t.Label G}
  {m : PrimeMotion P G} {r : Scalar R}
  {p : Passage U (fun _ => R) R} {f : Arith.Map R R}
  {s : k →+* R.k} [U.CI]

theorem replay
    {v : J → TimeGroup G → E} (h : HasBatch s m U v)
    (hc : ∀ j, Continuous (v j))
    (hn : ∀ j z, ‖v j z‖^2 = z.scale * ‖v j 1‖^2)
    (runner : ScalarRunner p f l m r l m r)
    (land : LandLaw s p r) (refl : Reflections s p r) :
    ∃ b : J → m.height r false, ∀ j j' z,
      ⟪v j z, v j' 1⟫_ℝ = Real.sqrt z.scale *
        ⟪(m.heightRep r false).ρ z⁻¹ (b j), b j'⟫_ℝ := by
  obtain ⟨D,x,dr,base,moved,pulse,gram⟩ := h
  have valid (j) : (D j).Valid p r := by
    obtain ⟨y,e,g⟩ := base j
    obtain ⟨A,la,ha,fa⟩ := land g
    refine ⟨by simp [dr], A,e.symm ▸ la,ha, fun W => by rw [dr]; exact fa W⟩
  choose A la ha _ using fun j z => land (pulse j (tendsto_const_nhds (x := z)))
  let a (j) (z : TimeGroup G) : r.H := r.vec (A j z) 1
  have pair (j j' z w) : ⟪a j z,a j' w⟫_ℝ = ⟪v j z, v j' w⟫_ℝ :=
    refl (pulse j tendsto_const_nhds) (pulse j' tendsto_const_nhds)
      (la j z) (la j' w) (ha j z) (ha j' w)
      (gram j j' tendsto_const_nhds tendsto_const_nhds)
  have cont (j) : Continuous (a j) := by
    refine continuous_iff_continuousAt.mpr fun z => tendsto_iff_dist_tendsto_zero.mpr ?_
    have e (w) : dist (a j w) (a j z) = dist (v j w) (v j z) := by
      rw [dist_eq_norm,dist_eq_norm,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left,inner_sub_right,pair]
    simp_rw [e]
    exact tendsto_iff_dist_tendsto_zero.mp (hc j |>.continuousAt)
  have norm (j z) : ‖a j z‖^2 = z.scale * (D j).r (Width.sq 1) := by
    rw [← real_inner_self_eq_norm_sq,pair, real_inner_self_eq_norm_sq,hn,dr]
    have e : (Width.sq (1 : Unit → GaussRat)).unary = 1 := by simp [Width.unary, Width.sq]; rfl
    rw [e, Rat.cast_one, one_mul]
  have ref (j w) : (D j).Reference p r 1 (a j w) (fun z => ⟪a j z,a j w⟫_ℝ) := by
    have cast : GaussRat.toComplex ∘ (1 : Unit → GaussRat) = 1 := by
      funext _; simp
    refine ⟨⟨Unit,inferInstance,_, A j w, 1, la j w, ha j w, by rw [cast]⟩,
      (cont j).inner continuous_const, ?_⟩
    intro z t ht
    obtain ⟨B,lb,hb,fb⟩ := land (pulse j ht)
    refine ⟨B,by rw [moved]; exact lb,hb,fun W => ?_,?_⟩
    · rw [dr, mul_left_comm, ← hn]
      exact fb W
    · rw [cast,pair]
      exact refl (pulse j ht) (pulse j tendsto_const_nhds) lb (la j w) hb (ha j w)
        (gram j j ht tendsto_const_nhds)
  choose b hb orbit using fun j => VerticalAPI.lift runner (valid j) 1 (a j) (cont j)
    (norm j) (fun z => Submodule.le_topologicalClosure _
      (Submodule.subset_span (show _ from ref j z)))
  refine ⟨b,fun j j' z => ?_⟩
  rw [← pair, ← hb j', orbit,Complex.coe_smul,real_inner_smul_left]
  rfl
