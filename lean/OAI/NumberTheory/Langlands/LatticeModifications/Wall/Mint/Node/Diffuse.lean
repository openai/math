module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Tone
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Mask

/-! # Acting on a sample with a polynomial -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
open AG _root_.CategoryTheory Space locus

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]

section
open MvPolynomial

@[elab_as_elim]
lemma hom_ind {ι : Type} {p : ℕ → MvPolynomial ι ℚ → Prop}
    {n : ℕ} {P : MvPolynomial ι ℚ} (h : P.IsHomogeneous n)
    (zero : ∀ n, p n 0)
    (add : ∀ n x y, p n x → p n y → p n (x+y))
    (const : ∀ q : ℚ, p 0 (q • (1 : MvPolynomial ι ℚ)))
    (var : ∀ n x i, p n x → p (n+1) (X i * x)) : p n P := by
  rw [P.as_sum]
  refine Finset.sum_induction _ _ (add n) (zero _) fun d m => ?_
  have e := h (mem_support_iff.mp m)
  have : d.degree = n := by rw [Finsupp.degree_eq_weight_one]; exact e
  rw [← this]
  generalize P.coeff d = q
  clear this e m
  induction d using Finsupp.induction with
  | zero =>
    simpa only [smul_eq_C_mul,mul_one,map_zero] using! const q
  | single_add i b d _ neq ih =>
    clear neq
    induction b with
    | zero => simpa
    | succ b g =>
      rw [add_comm b 1,Finsupp.single_add,add_assoc,
        map_add,Finsupp.degree_single,add_comm 1 _]
      simpa [X,monomial_mul_monomial] using var _ _ i g

end

variable [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
  [ChowCharge k] [ChargeAPI k]
  [Orientation k] [CycleAPI k] [FlatAPI k] [EulerAPI k] [ChernAPI k]
  [StampChargeAPI k] [WK.StackAPI k]
  {X Y : Node k} {U : Set X.space.Pt} {ι τ : Type} [Finite ι]
  {H : (ι → ℝ) →ₗ[ℝ] EPicR Y.gd}

lemma diffuse (u : Y.Map X)
    {b Q z} (d : X.Dark U z) (c : Y.Scales H b (u.kPull z) Q)
    {L : τ → ELine X.gd} {x : τ → ι → ℝ}
    (meas : ∀ i, EPicR.cls ((L i).pull u.map) = H (x i))
    {n} {P : MvPolynomial τ ℚ} (h : P.IsHomogeneous n) :
    ∃ y, X.Dark U y ∧
      Y.Scales H (b+n) (u.kPull y) (MvPolynomial.aeval (fun i => Dir (x i)) P * Q) ∧
      ∀ {T} (t : EO.Profile X.gd T) {s} (e : t.Cut X.cap s) {M}, Swatch L t M →
        ∀ {a}, (t.act e (EO.charge z)).Leads b a →
        (t.act e (EO.charge y)).Leads (b+n)
          (Op.scale (MvPolynomial.aeval (fun i => c1 (M i).val) P) a) := by
  refine hom_ind h ?_ ?_ ?_ ?_
  · intro n
    refine ⟨0,fun _ => map_zero _,by simp [Scales.zero],?_⟩
    intro T t s e _ _ _ _
    have r := (proper (e.closed X.closed)).rep
    simp only [map_zero,LinearMap.zero_apply]
    exact ⟨fun _ _ => map_zero (Op.partₗ r _), map_zero (Op.partₗ r _)⟩
  · rintro n p q ⟨w,l,g,f⟩ ⟨w',l',g',f'⟩
    refine ⟨w+w',fun r => by rw [map_add,l,l',add_zero], by
      rw [map_add,map_add,add_mul]; exact g.add g', ?_⟩
    intro T t s e _ m _ lead
    rw [map_add,map_add,map_add,map_add,LinearMap.add_apply]
    exact lead_add (proper (e.closed X.closed)).rep (f t e m lead) (f' t e m lead)
  · intro q
    refine ⟨q • z,fun r => by rw [map_smul,d,smul_zero], by
      rw [map_smul,map_smul,map_one,smul_mul_assoc,one_mul]; exact c.smul q, ?_⟩
    intro T t s e _ _ _ lead
    have r := (proper (e.closed X.closed)).rep
    rw [map_smul,map_smul,map_smul,map_one,map_smul,LinearMap.smul_apply,Op.scale_one r,
      Nat.cast_zero,add_zero]
    exact lead_smul r lead q
  · rintro n p i ⟨w,l,g,f⟩
    refine ⟨X.delta (L i) w,fun r => ?_, by
      rw [u.kPull_delta,map_mul,MvPolynomial.aeval_X,mul_assoc]; exact g.delta (meas i),?_⟩
    · rw [Inside.pull,delta,WK.pullG_mul _ (Set.subset_univ _) r.sub _ Set.inter_subset_right,
        show WK.pullG _ _ w = 0 from l r,map_zero]
    · intro T t s e _ m _ lead
      rw [map_mul,MvPolynomial.aeval_X,Op.scale_mul (proper (e.closed X.closed)).rep,
        Nat.cast_add,Nat.cast_one,← add_assoc,add_comm _ (1:ℤ)]
      exact delta_leads m (f t e m lead) i

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
