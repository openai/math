module

public import OAI.NumberTheory.Transcendence.ACF.Spread

public import OAI.NumberTheory.Transcendence.MumfordTate.J.SpreadEtale
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Symbolic
public import OAI.NumberTheory.Transcendence.MumfordTate.J.BoundaryFiniteness

/-!
# Effective spread bound for finite-étaleness

Clear denominators in the two kinds of polynomial certificates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {G : Model n} {c : Cover G}
variable {A R : Type} [CommRing A] [CommRing R]

local notation "GLm" => GeneralLinearGroup.map

open MvPolynomial Effective

namespace Inverted

/-- A localization in which to work. -/
lemma localization (b : ℕ) (h : Inverted b R) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra A ℚ) (_ : Algebra A ℂ)
      (_ : IsScalarTower A ℚ ℂ) (_ : Algebra A R)
      (M : Submonoid ℤ) (_ : IsLocalization M A), Inverted b A := by
  let M := Submonoid.closure {z : ℤ | ∃ n : ℕ, 0 < n ∧ n ≤ b ∧ z = n}
  let A := Localization M
  have aux {S : Type} [CommRing S] (hs : Inverted b S) (y : M) :
      IsUnit (algebraMap ℤ S y.val) := by
    have : M ≤ (IsUnit.submonoid S).comap (algebraMap ℤ S) := Submonoid.closure_le.mpr (by
      rintro _ ⟨n,hn,hle,rfl⟩
      change IsUnit (algebraMap ℤ S n)
      simpa using hs _ hn hle)
    exact this y.property
  have hq : Inverted b ℚ := fun n hn _ => isUnit_iff_ne_zero.mpr (by exact_mod_cast hn.ne')
  let := (IsLocalization.lift (S := A) (aux hq)).toAlgebra
  let := Algebra.compHom ℂ (algebraMap A ℚ)
  refine ⟨A, inferInstance, inferInstance, inferInstance, .of_algebraMap_eq' rfl,
    (IsLocalization.lift (aux h)).toAlgebra, M, ?_, fun n hn hle => ?_⟩
  · convert! (show IsLocalization M (Localization M) from inferInstance) using 1
    exact Subsingleton.elim ..
  simpa using IsLocalization.map_units A
    (⟨n,Submonoid.subset_closure ⟨n,hn,hle,rfl⟩⟩ : M)

def bound {σ ι : Type} [Fintype ι] (P : ι → MvPolynomial σ ℚ) : ℕ :=
  ∑ i, ∑ r ∈ (P i).coeffs, r.den

@[effect] lemma can_bound :
    Can (ALL (σ ι : Type) [Fintype ι] [ERep σ] [ERep ι],
      finData σ ⟶ₑ finData ι ⟶ₑ getE (@bound σ ι _)) := by
  unfold bound
  eff

lemma clear {σ ι : Type} [Fintype ι] (P : ι → MvPolynomial σ ℚ)
    [Algebra A ℚ] [Algebra A ℂ] [IsScalarTower A ℚ ℂ]
    {b : ℕ} (h : Inverted b A) (hle : bound P ≤ b) :
    ∃ Q : ι → MvPolynomial σ A, ∀ i (x : σ → ℂ), aeval x (Q i) = aeval x (P i) := by
  have hp (i : ι) : P i ∈ Set.range (MvPolynomial.map (algebraMap A ℚ)) := by
    refine mem_range_map_iff_coeffs_subset.mpr fun r hr => ?_
    have hd : r.den ≤ bound P := calc
      _ ≤ ∑ q ∈ (P i).coeffs, q.den := Finset.single_le_sum (f := Rat.den)
        (fun _ _ => Nat.zero_le _) hr
      _ ≤ _ := Finset.single_le_sum (f := fun j => ∑ q ∈ (P j).coeffs, q.den)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    obtain ⟨t,ht⟩ := isUnit_iff_exists_inv.mp (h _ r.den_pos (hd.trans hle))
    have e : (r.den : ℚ) * algebraMap A ℚ t = 1 := by simpa using congrArg (algebraMap A ℚ) ht
    exact ⟨r.num * t, by rw [map_mul, map_intCast, ← Rat.mul_den_eq_num, mul_assoc, e, mul_one]⟩
  choose Q hQ using hp
  exact ⟨Q, fun i x => by rw [← hQ, aeval_map_algebraMap]⟩

end Inverted

namespace Cover

def QBound (c : Cover G) (b : ℕ) : Prop :=
  ∀ {R : Type} [CommRing R], Inverted b R →
  c.H.ClosureIdeal R → G.ClosureIdeal R → Algebra.Smooth R (c.H.Coord R) →
  ∃ φ : G.Coord R →ₐ[R] c.H.Coord R, (∀ i, φ (G.coord R i) = c.H.coord R (c.locIdx i)) ∧
    φ.toRingHom.Finite ∧ φ.toRingHom.Etale

open ACF ACF.Spread

theorem can_power [Logic] [EnumQbar] :
    Can (ALL (n : Type) [Fintype n] [DecidableEq n] [ERep n],
      finData n ⟶ₑ INPUT (G : Model n) (c : Cover G), ALL (_ : c.Good),
        FIND z : ℕ × c.PowerPoly ℚ, 0 < z.1 ∧ c.PowerCert z.1 z.2) := by
  eff_intro' n G c hc
  eff_search
  · obtain ⟨a,ha⟩ := hc.iso.powerCert
    exact ⟨⟨_,a⟩,hc.iso.order_pos,ha⟩
  · eff
  eff_intro z
  eff_have : getE (c.PowerCert z.1 z.2)
  · eff_apply (Closed.decide (algebraMap qbar ℂ))
    unfold PowerCert
    acf_eff
  eff

theorem can_qBound [Logic] [EnumQbar] [FinitenessToolkit] :
    Can (ALL (n : Type) [Fintype n] [DecidableEq n] [ERep n],
      finData n ⟶ₑ INPUT (G : Model n) (c : Cover G), ALL (_ : c.Good),
      FIND b : ℕ, c.QBound b) := by
  eff_intro' n G c hc
  eff_obtain z hz := can_power n G c hc
  any_goals try eff
  eff_obtain f hf := can_choose_find (Bool × Fin c.m × Fin c.m)
    (fun _ => Σ d : ℕ, Fin d → MvPolynomial (Bool × n × n) ℚ)
    (fun j x => c.MonicCert j x.1 x.2)
  · eff
  · eff_apply FinitenessToolkit.can n G c hc
    all_goals eff
  let B := ∑ j, Inverted.bound (f j).2
  let b := max z.1 (max (Inverted.bound z.2) B)
  eff_use b
  · eff
  intro R _ hr hs ht sm
  obtain ⟨A,_,_,_,_,_,M,_,hA⟩ := Inverted.localization b hr
  have hu := hc.iso.toIsHom.extendClosure (hs.map (algebraMap R (c.H.Coord R)))
    (ht.map (algebraMap R _))
  refine ⟨coordMap hs hu, coordMap_coord hs hu, finite_coordMap _ (fun j => ?_), ?_⟩
  · have hle : Inverted.bound (f j).2 ≤ B :=
      Finset.single_le_sum (f := fun j => Inverted.bound (f j).2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    obtain ⟨a,e⟩ := Inverted.clear (f j).2 hA
      (hle.trans (le_max_of_le_right (le_max_right ..)))
    exact coordMap_isIntegral hs hu ht M hc.iso.toIsHom j a (fun y hy => by
      unfold monicExpr
      simp only [e]
      exact hf j y hy)
  · obtain ⟨a,e⟩ := Inverted.clear z.2 hA (le_max_of_le_right (le_max_left ..))
    exact coordMap_etale M hc.iso hs hu ht (hr z.1 hz.1 (le_max_left ..))
      (show c.PowerCert z.1 a from fun y hy j => (e ..).trans (hz.2 y hy j))

end Cover
end OAI.NumberTheory.Transcendence.MumfordTate.J
