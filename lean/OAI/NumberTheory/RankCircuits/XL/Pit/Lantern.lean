module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Spark

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

open Filter Topology

/-- An eigenroot means a nonzero element transforming according to the cocycle c. -/
def Glow {H : Subgroup (G p)} (c : H → F p) (r : QL p) : Prop :=
  r ≠ 0 ∧ ∀ h : H, h.val r = μ (c h) * r

lemma Glow.multiply {H : Subgroup (G p)} {c d e : H → F p} {r s : QL p}
    (hr : Glow c r) (hs : Glow d s) (he : ∀ h, e h = c h + d h) :
    Glow e (r*s) := by
  refine ⟨mul_ne_zero hr.1 hs.1, fun h => ?_⟩
  rw [map_mul, hr.2, hs.2, he, μ_add, mul_mul_mul_comm]

lemma Glow.scale {H : Subgroup (G p)} {c : H → F p} {r s : QL p}
    (hr : Glow c r) (hs : s ≠ 0) (hf : ∀ h : H, h.val s = s) :
    Glow c (s*r) := by
  refine ⟨mul_ne_zero hs hr.1, fun h => ?_⟩
  rw [map_mul, hf, hr.2, mul_left_comm]

lemma Glow.ratio {H : Subgroup (G p)} {c : H → F p} {r s : QL p}
    (hr : Glow c r) (hs : Glow c s) (h : H) : h.val (r / s) = r / s := by
  rw [map_div₀, hr.2, hs.2, mul_div_mul_left _ _ (μ_ne _)]

variable {H : Subgroup (G p)} {c : H → F p}

private def slot (E : IntermediateField ℚ_[p] (QL p)) (h : H) : E →ₐ[ℚ_[p]] QL p :=
  h.val.toAlgHom.comp E.val

private lemma cut (hc : Continuous c)
    (hd : ∀ g h, c (g*h) = c g + ω p g.val * c h) :
    ∃ E : IntermediateField ℚ_[p] (QL p), FiniteDimensional ℚ_[p] E ∧
      ∀ g h, slot E g = slot E h → c g = c h := by
  have near : {g | c g = c 1} ∈ 𝓝 (1 : H) :=
    hc.continuousAt (isOpen_discrete {c 1} |>.mem_nhds rfl)
  rw [nhds_subtype] at near
  obtain ⟨U,hU,hu⟩ := mem_comap.mp near
  obtain ⟨E,hfin,hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).mp hU
  refine ⟨E,hfin,fun g h eq => ?_⟩
  have h0 : c (g⁻¹*h) = c 1 := by
    apply hu
    apply hE
    apply (E.mem_fixingSubgroup_iff _).mpr
    intro x hx
    have : g.val x = h.val x := DFunLike.congr_fun eq ⟨x,hx⟩
    change (g.val⁻¹ * h.val) x = x
    rw [AlgEquiv.mul_apply, ← this, ← AlgEquiv.mul_apply, inv_mul_cancel]
    rfl
  simpa only [mul_one, mul_inv_cancel_left] using
    (show c (g * 1) = c (g * (g⁻¹*h)) from by rw [hd,hd g (_*_),h0])

lemma finds_glow (hc : Continuous c) (hd : ∀ g h, c (g*h) = c g + ω p g.val * c h) :
    ∃ r, Glow c r := by
  obtain ⟨E,hfin,hE⟩ := cut hc hd
  let f := slot (H := H) E
  let I := Set.range f
  let i (g : H) : I := ⟨f g,g,rfl⟩
  have surj : Surjective i := by rintro ⟨_,g,rfl⟩; exact ⟨g,rfl⟩
  choose s hs using (fun j => surj j)
  let a (j : I) := μ (-c (s j))
  have ha (g : H) : a (i g) = μ (-c g) := by
    unfold a
    rw [hE _ g (congrArg Subtype.val (hs (i g)))]
  let := Fintype.ofFinite I
  obtain ⟨x,hx⟩ : ∃ x : E, ∑ j : I, a j * j.val x ≠ 0 := by
    by_contra! hh
    have li := (linearIndependent_algHom_toLinearMap ℚ_[p] E (QL p)).comp
      (fun j : I => j.val) Subtype.val_injective
    apply μ_ne (-c (s (i 1)))
    refine Fintype.linearIndependent_iff.mp li a ?_ (i 1)
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    exact hh x
  refine ⟨_,hx,fun g => ?_⟩
  let u (j : I) := i (g * s j)
  have hu (h : H) : u (i h) = i (g*h) := by
    apply Subtype.ext
    apply AlgHom.ext
    intro y
    exact congrArg g.val (DFunLike.congr_fun (congrArg Subtype.val (hs (i h))) y)

  have bu : Bijective u := Finite.surjective_iff_bijective.mp fun j =>
    ⟨i (g⁻¹ * s j), by rw [hu,mul_inv_cancel_left,hs]⟩
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.ofBijective u bu) _ _ (fun j => ?_)
  rw [Equiv.ofBijective_apply]
  obtain ⟨h,rfl⟩ := surj j
  rw [hu, ha, ha, map_mul, μ_act, ← mul_assoc, ← μ_add, hd,
    neg_add, add_neg_cancel_left, mul_neg]
  rfl

end OAI.NumberTheory.RankCircuits.XL.Pit
