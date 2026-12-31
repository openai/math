module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Separation

/-!
# Corner estimate

If two corner vertices are close on the other incident vertices
(reached at two different tags), the relative frame has entries
integral up to *each* of two denominators. Thus we can bound
the depth loss by a separator.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open Gauge (matrix)

variable {n : ℕ} {E : Type}

section
variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
local notation "ι" => algebraMap A R

omit [Algebra A R] in
/-- Gauge lift when entries and inverse entries are integral. -/
lemma lift_gauge {f : A →+* R} (hf : ∀ w, f w = 1 → IsUnit w)
    {g : Gauge n E R}
    (hg : ∀ e i j, ∃ w, f w = matrix g e i j)
    (hh : ∀ e i j, ∃ w, f w = matrix g⁻¹ e i j) :
    ∃ x, Gauge.map f x = g := by
  choose a ha using hg
  choose b hb using hh
  have unit (e) : IsUnit (Matrix.of (a e)) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_of_mul_isUnit_left (y := (Matrix.of (b e)).det)
    apply hf
    rw [← Matrix.det_mul, RingHom.map_det, map_mul,
      show f.mapMatrix (Matrix.of _) = _ from Matrix.ext (ha e),
      show f.mapMatrix (Matrix.of _) = _ from Matrix.ext (hb e)]
    change ((g e).val * (g e)⁻¹.val).det = _
    simp
  refine ⟨fun e => (unit e).unit, ?_⟩
  exact funext fun e => Units.ext (Matrix.ext (ha e))

/-- Denominator bound from one edge. -/
lemma bound {g g' : Gauge n E R} {x : Step n E} {Y} {z : Rˣ} {t : A}
    (hz : ι t = z.val)
    (h : x.Modifies z (Coset.mk A g) Y) (h' : x.Modifies z (Coset.mk A g') Y) :
    ∃ m, MatFamily.map ι m = z.val • matrix (g⁻¹*g') := by
  obtain ⟨a, rfl⟩ := (Step.modifies_mk ..).mp h
  obtain ⟨c, hc⟩ := (Step.modifies_mk ..).mp h'
  obtain ⟨b, e⟩ := Coset.mk_eq_mk.mp hc.symm
  refine ⟨matrix a * x.shrink t * matrix b * x.rev.shrink t * matrix c⁻¹, ?_⟩
  simp only [map_mul, ← Gauge.matrix_map, Step.map_shrink, hz]
  -- e with diagonal both sides, multiply by same scalar.
  obtain ⟨u, hu⟩ := shrink_scale_diag x z
  have k : matrix (g * Gauge.map ι a) * x.shrink z.val * matrix (Gauge.map ι b) =
      matrix (g' * Gauge.map ι c) * x.shrink z.val := by
    rw [hu, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      ← map_mul, ← map_mul, e, map_mul]
  replace k := congrArg (fun v => matrix g⁻¹ * v * x.rev.shrink z.val *
    matrix (Gauge.map ι c⁻¹)) k
  simpa only [map_mul, map_inv, mul_assoc, drop_matrix, Step.shrink_mul_shrink_rev,
    smul_mul_assoc, one_mul, mul_smul_comm, Gauge.matrix_mul_matrix_inv, mul_one] using k

open Ideal.Quotient (mk)

lemma reduce {I : Ideal R} {x : Step n E} {z : Rˣ} {X Y : Coset n E A R}
    (h : x.Modifies z X Y) :
    x.Modifies (Units.map (mk I).toMonoidHom z) (X.reduce I) (Y.reduce I) := by
  obtain ⟨g, rfl, rfl⟩ := h
  refine ⟨Gauge.map (mk I) g, rfl, ?_⟩
  rw [Coset.reduce_mk, map_mul, x.map_diag]

lemma entry_bound {I : Ideal R} {x : Step n E} {g g' : Gauge n E R} {Y Y'}
    {z : Rˣ} {t : A} (hz : ι t = z.val)
    (h : x.Modifies z (Coset.mk A g) Y) (h' : x.Modifies z (Coset.mk A g') Y')
    (hy : Coset.Close I Y Y') (e i j) :
    ∃ w, ι w - ι t * matrix (g⁻¹*g') e i j ∈ I := by
  have h₁ := reduce (I := I) h
  have h₂ := reduce (I := I) h'
  rw [show Y.reduce I = _ from hy] at h₁
  obtain ⟨m, hm⟩ := bound (t := t) (congrArg (mk I) hz) h₁ h₂
  rw [← map_inv, ← map_mul] at hm
  refine ⟨m e i j, Ideal.Quotient.eq.mp ?_⟩
  rw [map_mul, hz]
  exact congrArg (· e i j) hm
end

variable {p : ℕ} {K : Type} [Fact p.Prime] [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

open Tags _root_.OAI.NumberTheory.Langlands.Witt
open _root_.WittVector (teichmuller)

local notation "A" => WittVector p (unitBall K)
local notation "R" => Frame p K
local notation "ι" => algebraMap A R
local notation "L(" t ")" => -Real.log ‖t‖

variable {t : unitBall K} {s : ℝ} {γ α : Tag p K}

variable {I J : Ideal (Frame p K)}

lemma salvage (h : Separates γ α t) (hI : I ≤ depth p K L(t))
    (div : ∀ z, ι (teichmuller p t) * z ∈ I → z ∈ J)
    {x : R} (hg : ∃ w, ι w - ι γ.α * x ∈ I) (ha : ∃ w, ι w - ι α.α * x ∈ I) :
    ∃ w, ι w - x ∈ J := by
  obtain ⟨w, hw⟩ : ∃ w, ι w - ι (teichmuller p t) * x ∈ I := by
    obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.mp h.mem
    obtain ⟨c, hc⟩ := hg
    obtain ⟨d, hd⟩ := ha
    refine ⟨a*c+b*d, ?_⟩
    rw [← e, map_add, map_add, add_mul, add_sub_add_comm]
    simp only [map_mul, mul_assoc, ← mul_sub]
    exact add_mem (I.mul_mem_left _ hc) (I.mul_mem_left _ hd)
  have hw' : w ∈ integralDepth p K L(t) := by
    rw [← map_depth_iff]
    simpa only [sub_add_cancel] using
      add_mem (hI hw) (Ideal.mul_mem_right x _ (map_depth_iff.mpr (mem_loss h.ne)))
  obtain ⟨u, rfl⟩ := dvd_of_loss h.ne hw'
  exact ⟨u, div _ (by rwa [mul_sub, ← map_mul])⟩

variable {x y : Step n E} {X X' Y Y' Z Z' :
  Coset n E (WittVector p (unitBall K)) (Frame p K)}

open Ideal.Quotient (mk)

lemma corner_aux (h : Separates γ α t) (hI : I ≤ depth p K L(t))
    (div : ∀ z, ι (teichmuller p t) * z ∈ I → z ∈ J)
    (hs : 0 < s) (hJ : J ≤ depth p K s)
    (hY : x.Modifies γ.z X Y) (hZ : y.Modifies α.z X Z)
    (hY' : x.Modifies γ.z X' Y') (hZ' : y.Modifies α.z X' Z')
    (hy : Coset.Close I Y Y') (hz : Coset.Close I Z Z') :
    Coset.Close J X X' := by
  obtain ⟨g⟩ := X
  obtain ⟨g'⟩ := X'
  have ex : ∃ a, Gauge.map ((mk J).comp ι) a = Gauge.map (mk J) (g⁻¹*g') := by
    apply lift_gauge
    · intro w hw
      apply unit_of_deep hs
      rw [← map_depth_iff]
      refine hJ (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
      rw [map_sub, map_one, map_sub, map_one]
      exact sub_eq_zero.mpr hw.symm
    · intro e i j
      obtain ⟨w, hw⟩ := salvage h hI div (entry_bound rfl hY hY' hy e i j)
        (entry_bound rfl hZ hZ' hz e i j)
      exact ⟨w, Ideal.Quotient.eq.mpr hw⟩
    · rw [← map_inv, mul_inv_rev, inv_inv]
      intro e i j
      obtain ⟨w, hw⟩ := salvage h hI div (entry_bound rfl hY' hY hy.symm e i j)
        (entry_bound rfl hZ' hZ hz.symm e i j)
      exact ⟨w, Ideal.Quotient.eq.mpr hw⟩

  obtain ⟨a, ha⟩ := ex
  refine Coset.close_mk.mpr ⟨a, ?_⟩
  rw [Gauge.Congr, map_mul, ← Gauge.map_comp_apply, ha, ← map_mul, mul_inv_cancel_left]

public theorem Separates.corner (h : Separates γ α t)
    (hY : x.Modifies γ.z X Y) (hZ : y.Modifies α.z X Z)
    (hY' : x.Modifies γ.z X' Y') (hZ' : y.Modifies α.z X' Z')
    (hs : L(t) < s)
    (hy : Coset.Close (depth p K s) Y Y') (hz : Coset.Close (depth p K s) Z Z') :
    Coset.Close (depth p K (s - L(t))) X X' :=
  corner_aux h (depth_anti hs.le) (fun _ => divide_depth h.ne) (sub_pos.mpr hs) le_rfl
    hY hZ hY' hZ' hy hz

public theorem Separates.corner_eq (h : Separates γ α t)
    (hY : x.Modifies γ.z X Y) (hZ : y.Modifies α.z X Z)
    (hY' : x.Modifies γ.z X' Y) (hZ' : y.Modifies α.z X' Z) :
    X = X' := by
  refine Coset.close_bot.mp (corner_aux (I := ⊥) h bot_le ?_ zero_lt_one bot_le
    hY hZ hY' hZ' rfl rfl)
  intro z hz
  have he : z = 0 := by
    apply Frame.sep
    intro r
    have hr := divide_depth (s := r * Real.log p + L(t)) h.ne
      (bot_le (a := depth p K _) hz)
    rwa [add_sub_cancel_right, depth, mul_div_cancel_right₀ _ log_prime_pos.ne'] at hr
  rw [he]
  exact zero_mem _

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
