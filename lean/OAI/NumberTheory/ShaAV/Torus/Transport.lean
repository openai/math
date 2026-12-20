module
public import OAI.NumberTheory.ShaAV.Torus.Conj
public import OAI.NumberTheory.ShaAV.Torus.Arch

/-!
# Uniform constants at archimedean worlds

There are only finitely many coordinate-conjugate presentations to
consider, up to reindexing by automorphisms.
-/

public section
noncomputable section

namespace SAV.Torus

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits.EC

/-- Uniformization at the identity world, without arithmetic hypotheses. -/
@[expose] def BaseUniform : Prop :=
  ∀ X : AV, ∃ t : X ≃+ Torus X.g,
    @Continuous _ _ _ X.toPV.top t.symm ∧
    ∃ C > (0 : ℝ), ∀ x y : X,
      dist (t x) (t y) ≤ C * X.chord (.inf 1) x y ∧
      X.chord (.inf 1) x y ≤ C * dist (t x) (t y)

theorem BaseUniform.kit (h : BaseUniform) : TorusKit where
  torus X := by obtain ⟨t,ht,_⟩ := h X; exact ⟨t,ht⟩

private theorem chord_transport (X : PV) (e e' : AutC) (x y x' y' : X)
    (hx : ∀ i, e (X.coord x i) = e' (X.coord x' i))
    (hy : ∀ i, e (X.coord y i) = e' (X.coord y' i)) :
    X.chord (.inf e) x y = (X.conj e').chord (.inf 1) x' y' := by
  let w := World.inf e
  let w' := World.inf 1
  have hsx : X.size w x = (X.conj e').size w' x' :=
    World.sup_congr w (fun i => congrArg norm (hx i))
  have hsy : X.size w y = (X.conj e').size w' y' :=
    World.sup_congr w (fun i => congrArg norm (hy i))
  unfold PV.chord World.wedge
  rw [hsx, hsy]
  apply congrArg (· / _)
  apply World.sup_congr
  rintro ⟨i,j⟩
  change ‖e (X.coord x i * X.coord y j - X.coord x j * X.coord y i)‖ = _
  rw [map_sub, map_mul, map_mul, hx, hx, hy, hy]
  rfl

private theorem g_conj [TorusKit] (X : AV) (e : AutC) : (X.conj e).g = X.g := by
  have : (2 : ℕ) ^ (2 * (X.conj e).g) = 2 ^ (2 * X.g) :=
    ((X.conj e).torsion_card 2 (by decide)).symm.trans (X.torsion_card 2 (by decide))
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    ((pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective this)

/-- Transport the comparison through coordinates, with only finitely many conjugates
needed up to Galois action since the variety is defined over a number field. -/
theorem BaseUniform.archKit (h : BaseUniform) : ArchTorusKit where
  torus X halg := by
    letI := h.kit
    obtain ⟨F,hF,hX⟩ := halg.exists_defined
    let res (e : AutC) : F →ₐ[ℚ] ℂ := e.toRingHom.toRatAlgHom.comp F.val
    choose rep hr using (fun i : Set.range res => i.property)
    have H (i : Set.range res) :
        ∃ t : X ≃+ Torus X.g, ∃ C > (0 : ℝ), ∀ x y : X,
          let d := (X.conj (rep i)).chord (.inf 1) x y
          dist (t x) (t y) ≤ C * d ∧ d ≤ C * dist (t x) (t y) := by
      rw [← g_conj X (rep i)]
      obtain ⟨t,_,ht⟩ := h (X.conj (rep i))
      exact ⟨t,ht⟩
    choose t C hC ht using H
    obtain ⟨i₀,hi₀⟩ := Finite.exists_max C
    refine ⟨C i₀, hC i₀, fun e => ?_⟩
    let i : Set.range res := ⟨_,e,rfl⟩
    let g : AutC := (rep i)⁻¹ * e
    have hg : Fixes g F := by
      intro z hz
      have hze : rep i z = e z := DFunLike.congr_fun (hr i) ⟨z,hz⟩
      change (rep i).symm (e z) = z
      rw [← hze, RingEquiv.symm_apply_apply]
    have hs := hX hg
    refine ⟨hs.actEquiv.trans (t i), fun x y => ?_⟩
    have hc (z : X) (j) : e (X.coord z j) = rep i (X.coord (X.act g z) j) := by
      rw [hs.coord_act]
      exact ((rep i).apply_symm_apply _).symm
    rw [chord_transport _ _ _ _ _ _ _ (hc x) (hc y)]
    obtain ⟨ha,hb⟩ := ht i (X.act g x) (X.act g y)
    have hd := nonneg_of_mul_nonneg_right ((dist_nonneg).trans ha) (hC i)
    exact ⟨ha.trans (mul_le_mul_of_nonneg_right (hi₀ i) hd),
      hb.trans (mul_le_mul_of_nonneg_right (hi₀ i) dist_nonneg)⟩

end SAV.Torus
