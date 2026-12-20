module

public import OAI.NumberTheory.ShaAV.Line.Standard
import OAI.NumberTheory.ShaAV.AV.Equations
import OAI.NumberTheory.ShaAV.PV.Forms

/-!
# Cutting out the addition graph

For transferring a fixed approximate addition graph to actual points we need finite
polynomial equations for it, over the fixed field of definition, in three blocks of
possibly rescaled coordinates. We just use the finite equations of the variety and
its projective addition laws.
-/

namespace SAV.Trap

open OAI.NumberTheory.ShaFiniteness MvPolynomial

noncomputable section

/-- Vector representing a projective point. -/
@[expose] public def Represents (X : PV) (x : X) (u : X.ι → ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ u = c • X.coord x

/-- The addition graph, on the punctured cones. -/
@[expose] public def Graph (X : AV) (u : Fin 3 → X.ι → ℂ) : Prop :=
  ∃ x y, Represents X x (u 0) ∧ Represents X y (u 1) ∧ Represents X (x + y) (u 2)

variable {F : Amb}

private theorem write_poly {ι κ : Type} (p : MvPolynomial ι ℂ) (h : ∀ d, p.coeff d ∈ F)
    (u : ι → MvPolynomial κ F) :
    ∃ q : MvPolynomial κ F, ∀ z : κ → ℂ,
      aeval z q = p.eval (fun i => aeval z (u i)) := by
  have : p ∈ Set.range (MvPolynomial.map (algebraMap F ℂ)) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨⟨_, h d⟩, rfl⟩
  obtain ⟨p, rfl⟩ := this
  exact ⟨aeval u p, fun z => by rw [comp_aeval_apply, eval_map]; rfl⟩

private theorem cone (X : PV) (z : X.ι → ℂ) (hz : z ≠ 0) :
    (∃ x, Represents X x z) ↔ (∀ p : X.equations, p.val.eval z = 0) := by
  constructor
  · rintro ⟨x, c, -, rfl⟩ p
    obtain ⟨d, hd⟩ := PV.equations_homogeneous p.property
    rw [hd.eval_smul, PV.equations_eval p.property, mul_zero]
  · intro h
    have hk : X.I ≤ RingHom.ker (eval z) := by
      rw [← X.span_equations]
      exact Ideal.span_le.mpr fun p hp => h ⟨p, hp⟩
    obtain ⟨x, c, rfl⟩ := X.cut_smul hz fun _ p hp hv =>
      hk ((PV.mem_I_homogeneous hp).mpr (funext fun x => (X.ev_apply p x).trans (hv x)))
    exact ⟨x, c, by rintro rfl; simp at hz, rfl⟩

variable (X : AV) [X.Standard]

private def bi (u v : X.ι → ℂ) (i k : X.ι) :=
  (X.addPoly i k).eval (fun a => u (ofLex a).1 * v (ofLex a).2)

private theorem cross {x y : X} {u v z : X.ι → ℂ} (hu : Represents X x u)
    (hv : Represents X y v) (hz : z ≠ 0) :
    Represents X (x + y) z ↔
    ∀ i j k, bi X u v i k * z j - bi X u v j k * z i = 0 := by
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  have hf (i k) :
      bi X (a • X.coord x) (b • X.coord y) i k =
      (a * b) ^ 2 * (X.para x y * X.coord (x + y) i * X.coord (x - y) k) := by
    have eq : (fun p : (X.prod X).ι =>
        (a • X.coord x) (ofLex p).1 * (b • X.coord y) (ofLex p).2) =
        (a * b) • (X.prod X).coord (x, y) :=
      funext fun _ => mul_mul_mul_comm ..
    rw [bi, eq, (X.addPoly_homogeneous _ _).eval_smul, X.addPoly_eval]
  simp only [hf]
  constructor
  · rintro ⟨c, -, rfl⟩ i j k
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    have e : z = z (X.lead (x + y)) • X.coord (x + y) := by
      funext j
      have h' := h (X.lead (x + y)) j (X.lead (x - y))
      rw [X.coord_lead, X.coord_lead] at h'
      rw [Pi.smul_apply, smul_eq_mul]
      apply mul_left_cancel₀ (show (a * b) ^ 2 * X.para x y ≠ 0 by simp [ha, hb])
      linear_combination h'
    exact ⟨_, fun h0 => hz (e.trans (by rw [h0, zero_smul])), e⟩

/-- Fixed finite equations over any field of definition, describing the graph in the
domain of nonzero vectors. -/
public theorem graph_equations (h : X.Defined F) :
    ∃ (I : Type) (_ : Finite I) (p : I → MvPolynomial (Fin 3 × X.ι) F),
      ∀ u : Fin 3 → X.ι → ℂ, (∀ i, u i ≠ 0) →
        (Graph X u ↔ ∀ i, aeval (Function.uncurry u) (p i) = 0) := by
  let z (s : Fin 3) (i : X.ι) : MvPolynomial (Fin 3 × X.ι) F := MvPolynomial.X (s, i)
  have ez s i (u : Fin 3 → X.ι → ℂ) :
      aeval (Function.uncurry u) (z s i) = u s i := aeval_X ..
  choose eq heq using fun s (p : X.equations) =>
    write_poly _ (h.pv.coeff_equations p.property) (z s)
  choose add hadd using fun i k =>
    write_poly _ (h.addPoly_coeff_mem i k) (fun p => z 0 (ofLex p).1 * z 1 (ofLex p).2)
  let q (p : X.ι × X.ι × X.ι) :=
    add p.1 p.2.2 * z 2 p.2.1 - add p.2.1 p.2.2 * z 2 p.1
  refine ⟨_, inferInstance, Sum.elim (eq 0) (Sum.elim (eq 1) q), fun u hu => ?_⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, heq, q, map_sub,
    map_mul, hadd, ez]
  rw [← cone X _ (hu 0), ← cone X _ (hu 1)]
  exact ⟨fun ⟨x, y, hx, hy, hz⟩ => ⟨⟨x, hx⟩, ⟨y, hy⟩, (cross X hx hy (hu 2)).mp hz⟩,
    fun ⟨⟨x, hx⟩, ⟨y, hy⟩, hz⟩ => ⟨x, y, hx, hy, (cross X hx hy (hu 2)).mpr hz⟩⟩

end
end SAV.Trap
