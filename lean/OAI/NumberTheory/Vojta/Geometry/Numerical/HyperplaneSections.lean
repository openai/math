module

public import OAI.NumberTheory.Vojta.Geometry.Numerical.RestrictionInequalities
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalFunctions
import OAI.NumberTheory.Transcendence.Geo.Proj.Bertini
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed

/-!
# Geometry for estimates on sections

* Clopen induction.
* Pure dimension bookkeeping.
* Positive-dimensional smooth connected projective varieties
  over an infinite field admit smooth, nonempty hyperplane sections.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence TopologicalSpace

variable {k : Type} [Field k] {X Y : Scheme.{0}}

/-- Induction on nonempty schemes, splitting clopens. -/
public theorem clopen_induction [Nonempty X] [NoetherianSpace X]
    (P : Scheme.{0} → Prop)
    (base : ∀ (T : Scheme.{0}) [ConnectedSpace T], P T)
    (split : ∀ {T Y Z : Scheme.{0}} [Nonempty T] [Nonempty Y] [Nonempty Z]
      (j : Y ⟶ T) [IsClosedImmersion j] [IsOpenImmersion j]
      (i : Z ⟶ T) [IsClosedImmersion i] [IsOpenImmersion i],
      Set.range i = (Set.range j)ᶜ → P Y → P Z → P T) :
    P X := by
  suffices h : ∀ C : Closeds X, ∀ (T : Scheme.{0}) [Nonempty T]
      (f : T ⟶ X) [IsClosedImmersion f], Set.range f = C → P T from
    h ⟨_, (IsClosedImmersion.isClosedEmbedding (𝟙 X)).isClosed_range⟩ X (𝟙 X) rfl
  intro C
  induction C using (wellFounded_lt (α := Closeds X)).induction with
  | h C ih =>
    intro T _ f _ hf
    by_cases ht : PreconnectedSpace T
    · have : ConnectedSpace T := ⟨inferInstance⟩
      exact base T
    rw [preconnectedSpace_iff_clopen] at ht
    push Not at ht
    obtain ⟨u, hu, hne, hne'⟩ := ht
    let U : T.Opens := ⟨u, hu.isOpen⟩
    let V : T.Opens := ⟨uᶜ, hu.compl.isOpen⟩
    have : IsClosedImmersion U.ι :=
      ⟨⟨U.ι.isOpenEmbedding.isEmbedding, U.range_ι.symm ▸ hu.isClosed⟩⟩
    have : IsClosedImmersion V.ι :=
      ⟨⟨V.ι.isOpenEmbedding.isEmbedding, V.range_ι.symm ▸ hu.compl.isClosed⟩⟩
    have : Nonempty (U : Scheme) :=
      Set.nonempty_coe_sort.mpr hne
    have : Nonempty (V : Scheme) :=
      Set.nonempty_coe_sort.mpr (Set.nonempty_compl.mpr hne')
    have step {Y : Scheme.{0}} [Nonempty Y] (j : Y ⟶ T) [IsClosedImmersion j]
        (hj : Set.range j ≠ Set.univ) : P Y := by
      refine ih ⟨_, (j ≫ f).isClosedEmbedding.isClosed_range⟩ ?_ Y (j ≫ f) rfl
      rw [lt_iff_le_not_ge]
      change Set.range (j ≫ f) ⊂ (C : Set X)
      rw [← hf]
      constructor
      · rintro _ ⟨y, rfl⟩
        exact ⟨j y, rfl⟩
      · intro h
        refine hj (Set.eq_univ_of_forall fun t => ?_)
        obtain ⟨y, hy⟩ := h (Set.mem_range_self t)
        exact ⟨y, f.isClosedEmbedding.injective hy⟩
    exact split U.ι V.ι (by rw [U.range_ι, V.range_ι]; rfl)
      (step U.ι (by rw [U.range_ι]; exact hne'))
      (step V.ι (by rw [V.range_ι]; exact mt Set.compl_univ_iff.mp hne.ne_empty))

variable {π : X ⟶ Sp k} {d : ℕ}

/-- Pure dimension for a smooth variety. -/
@[expose] public def Pure (π : X ⟶ Sp k) (d : ℕ) : Prop :=
  ∀ x, π.rdim x = d

public theorem exists_pure [ConnectedSpace X] (π : X ⟶ Sp k) [Smooth π] :
    ∃ d, Pure π d :=
  ⟨π.rdim (Classical.ofNonempty : X), fun x =>
    Nat.cast_injective ((π.rdim_eq_dim x).trans (π.rdim_eq_dim _).symm)⟩

public theorem Pure.dim [Nonempty X] [Smooth π] (hp : Pure π d) :
    topologicalKrullDim X = d := by
  rw [π.dim_eq_iSup_rdim]
  unfold Pure at hp
  simp only [hp, iSup_const]

public theorem Pure.pull [Smooth π] (hp : Pure π d) (j : Y ⟶ X) [IsOpenImmersion j] :
    Pure (j ≫ π) d := by
  intro y
  rw [Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, hp (j y), zero_add]

public theorem nontrivial_of_dim (h : 0 < topologicalKrullDim X) : Nontrivial X :=
  (subsingleton_or_nontrivial X).resolve_left fun _ =>
    h.not_ge (topologicalKrullDim_zero_of_discreteTopology _)

variable [IsProjective π] {A : X.Line}

public theorem ample_of_very (ha : A.IsVeryAmple π) : A.IsAmple :=
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  ha.isAmple

variable [IsIntegral X]

/-- No section of a very ample bundle on a positive-dimensional integral
projective variety can be everywhere nonvanishing. -/
public theorem exists_zero [Nontrivial X] (ha : A.IsVeryAmple π)
    {s : X.Raw} (hs : A.Reg s) : ∃ x, ¬ IsUnit (s x) := by
  have := IsProjective.isProper π
  by_contra! h
  obtain ⟨u, rfl⟩ := (Pi.isUnit_iff.mpr h : IsUnit s)
  have e : LineBundle.Isomorphic 1 A := ⟨u, (mul_one _).trans hs.eq_principalLine.symm⟩
  exact not_big_one π (e.big_iff.mpr (ample_of_very ha).big)

/-- Existence of smooth hypersurface from Bertini. -/
public theorem hyperplane [Infinite k] [Smooth π] (ha : A.IsVeryAmple π)
    (hp : Pure π (d+1)) :
    ∃ (Z : Scheme.{0}) (_ : Nonempty Z) (j : Z ⟶ X) (_ : IsClosedImmersion j)
      (_ : IsProjective (j ≫ π)) (_ : Smooth (j ≫ π)) (_ : Pure (j ≫ π) d)
      (s : X.Raw), Cut j A s := by
  have := IsProjective.isProper π
  have h : π.SNC (fun (_ : Empty) => ⊤) := Scheme.Hom.snc_empty.mpr inferInstance
  obtain ⟨ι, _, t, ht, _⟩ := LineBundle.isVeryAmple_iff.mp ha
  let := Fintype.ofFinite ι
  obtain ⟨c, I, hI, hb⟩ := (h.bertini A.reg_zero ht.reg (ht.hasCoords.jetSeparatesAt π)).exists
  let s : X.Raw := ∑ i, π.spCoord (c i) * t i
  have hs : Cuts I A s := ⟨π.reg_sum_spCoord ht.reg c, by simpa only [zero_add] using hI⟩
  have hc : Cut I.subschemeι A s :=
    ⟨by rwa [I.ker_subschemeι], fun x =>
      isRegular_iff_mem_nonZeroDivisors.mpr (hs.regular (hb.isCartier none) x)⟩
  have := IsProjective.of_isClosedImmersion I.subschemeι
  refine ⟨_, ?_, I.subschemeι, inferInstance, inferInstance,
    (hb.stratum_one none I.ker_subschemeι).smooth, ?_, s, hc⟩
  · have : Nontrivial X := nontrivial_of_dim (by rw [hp.dim]; exact_mod_cast Nat.succ_pos d)
    obtain ⟨x, hx⟩ := exists_zero ha hs.reg
    obtain ⟨z, -⟩ := not_not.mp (mt (hc.unit_iff x).mpr hx)
    exact ⟨z⟩
  · intro z
    have hrd := (hb.sncAt (I.subschemeι z)).rdim_stratum_range
      (e := fun _ : Unit => none) (fun _ _ _ => rfl) (by rw [iSup_const]; exact I.ker_subschemeι)
    rw [hp _, Nat.card_unique] at hrd
    exact (Nat.succ.inj hrd).symm

end OAI.NumberTheory.Vojta.Geometry.Numerical
