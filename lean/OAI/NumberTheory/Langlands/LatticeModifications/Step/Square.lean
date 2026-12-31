module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Corner
public import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Close

/-!
# Comparing through two matches

At one edge, suppose the unperturbed pre and post frames on two
presentations match (as lattices, not necessarily with identical
bases). The pre transition defines a tangent transfer. Further,
if we perturb each edge slightly and the resulting post frames
*still* match, the perturbations agree to first order under this
transfer. All through a prescribed depth.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step

open Gauge Coset
open scoped Matrix

variable {n : ℕ} {E A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    {s : Step n E} {I : Ideal R} {t : A} {z : Rˣ}

lemma across_congr_diag (hz : algebraMap A R t = z.val)
    (u v : Gauge n E A) :
    s.Across (Ideal.Quotient.mk (I.comap (algebraMap A R)) t)
      (matrix (Gauge.map (Ideal.Quotient.mk _) u))
      (matrix (Gauge.map (Ideal.Quotient.mk _) v)) ↔
    Congr I (Gauge.map (algebraMap A R) u * s.diag z)
      (s.diag z * Gauge.map (algebraMap A R) v) := by
  let J := I.comap (algebraMap A R)
  let z' := Units.map (Ideal.Quotient.mk I).toMonoidHom z
  let f : A ⧸ J →+* R ⧸ I := Ideal.quotientMap I (algebraMap A R) le_rfl
  have inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk I (algebraMap A R b) = 0 → _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
    exact id
  have ft : f (Ideal.Quotient.mk J t) = z'.val :=
    congrArg (Ideal.Quotient.mk I) hz
  rw [across_iff_diag_map inj ft,Congr,map_mul,map_mul,map_diag]
  rfl

/-- A match yields a parabolic transition in every quotient through
the depth and the tag. -/
lemma exists_edge (hz : algebraMap A R t = z.val)
    {x y : Gauge n E R} {g : Gauge n E A}
    (h : Congr I (x * Gauge.map (algebraMap A R) g) y)
    (k : Close I (Coset.mk A (x * s.diag z)) (Coset.mk A (y * s.diag z)))
    (J : Ideal A) (hJ : I.comap (algebraMap A R) ≤ J) (ht : t ∈ J) :
    ∃ e : s.Edge (0 : A ⧸ J), Edge.src e = Gauge.map (Ideal.Quotient.mk J) g := by
  obtain ⟨g',hk⟩ := close_mk.mp k
  have H : Congr I (Gauge.map (algebraMap A R) g * s.diag z)
      (s.diag z * Gauge.map (algebraMap A R) g') := by
    have r := (h.mul (.refl _ (s.diag z))).trans hk.symm
    rw [mul_assoc, mul_assoc x (s.diag z), Congr, map_mul, map_mul _ x] at r
    exact mul_left_cancel r
  have := ((across_congr_diag hz g g').mpr H).map (Ideal.Quotient.factor hJ)
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr ht] at this
  exact ⟨Edge.mk (Gauge.map (Ideal.Quotient.mk J) g) (Gauge.map (Ideal.Quotient.mk J) g') this, rfl⟩

/-- Infinitesimal transfer from two matches. -/
lemma through_square (hz : algebraMap A R t = z.val)
    {x y : Gauge n E R} {g : Gauge n E A}
    (h : Congr I (x * Gauge.map (algebraMap A R) g) y)
    (k : Close I (Coset.mk A (x * s.diag z)) (Coset.mk A (y * s.diag z)))
    {a : A} (v w : s.UpperIdx → A)
    (k' : Close I
      (Coset.mk A (x * Gauge.map (algebraMap A R) (s.upper (a • v)) * s.diag z))
      (Coset.mk A (y * Gauge.map (algebraMap A R) (s.upper (a • w)) * s.diag z)))
    (J : Ideal A) (hJ : I.comap (algebraMap A R) ≤ J) (ht : t ∈ J)
    (ha : a * a ∈ J) (i : s.UpperIdx) :
    a * (v i - (s.rim g *ᵥ w) i) ∈ J := by
  let q := Ideal.Quotient.mk J
  obtain ⟨g₀,hg₀⟩ := exists_edge hz h k J hJ ht
  have h' : Congr I
      (x * Gauge.map (algebraMap A R) (s.upper (a • v)) *
        Gauge.map (algebraMap A R) ((s.upper (a • v))⁻¹ * g * s.upper (a • w)))
      (y * Gauge.map (algebraMap A R) (s.upper (a • w))) := by
    rw [map_mul,map_mul,map_inv,← mul_assoc,mul_assoc x,_root_.mul_inv_cancel_left]
    exact h.mul (.refl ..)
  obtain ⟨g₁,hg₁⟩ := exists_edge hz h' k' J hJ ht
  have map_sc (u : s.UpperIdx → A) : (fun i => q ((a • u) i)) = q a • (q ∘ u) :=
    funext fun i => map_mul q _ _
  rw [map_mul,map_mul,map_inv,← hg₀,map_upper,map_upper,map_sc,map_sc] at hg₁
  have sq : q a * q a = 0 := (map_mul q _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  have r := g₁.rimPart_src
  rw [hg₁,rimPart_perturbed _ _ sq,hg₀,← map_rim] at r
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q _ = 0
  rw [map_mul,map_sub,mul_sub,sub_eq_zero]
  have e : q ((s.rim g *ᵥ w) i) = ((s.rim g).map q *ᵥ (q ∘ w)) i := by
    simp [Matrix.mulVec, dotProduct]
  rw [e]
  exact congrFun r i

end OAI.NumberTheory.Langlands.LatticeModifications.Step
