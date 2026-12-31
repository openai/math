module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Capsule

/-!
# Over a neighborhood of the site: fibers and lifting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

open Envelope Bin Function CategoryTheory.Limits

variable {k : Type} [Field k] {A B V : CommAlgCat.{0} k}

private lemma enlarges {j : A ⟶ B} {w r : A} (h : Clears j w) (dvd : w ∣ r) :
    Clears j r := by
  obtain ⟨c, rfl⟩ := dvd
  refine ⟨h.inj, fun b => ?_⟩
  obtain ⟨a, n, eq⟩ := h.clears b
  exact ⟨c ^ n * a, n, by
    rw [mul_comm w c, map_mul, map_mul, mul_pow, map_pow, eq, mul_assoc]⟩

private lemma captures {j : A ⟶ B} {r : A} (h : Clears j r)
    {p q : PrimeSpectrum B} (eq : primeMap j p = primeMap j q)
    (avoid : r ∉ (primeMap j p).asIdeal) : p = q := by
  refine PrimeSpectrum.ext (Ideal.ext fun b => ?_)
  obtain ⟨a, n, ha⟩ := h.clears b
  have test (x : PrimeSpectrum B) (av : r ∉ (primeMap j x).asIdeal) :
      b ∈ x.asIdeal ↔ a ∈ (primeMap j x).asIdeal := by
    change _ ↔ j.hom a ∈ x.asIdeal
    rw [ha]
    exact ⟨x.asIdeal.mul_mem_left _, fun hb =>
      (x.isPrime.mem_or_mem hb).resolve_left fun hr => av (x.isPrime.mem_of_pow_mem _ hr)⟩
  rw [test p avoid, test q (eq ▸ avoid), eq]

namespace Capsule

open Langlands

variable {ρ : Type} {a : A ⟶ B} {x : B ⟶ CommAlgCat.of k k} {s : Set (PrimeSpectrum A)}
variable {t : A} {v : ρ → B} (P : Capsule a x s t v)

private lemma inj_u {p q : PrimeSpectrum P.C} (eq : primeMap P.u p = primeMap P.u q)
    (mem : primeMap (into P.χ) (primeMap P.u p) ∈ s) : p = q := by
  let L := pushout P.u P.u
  let l := pushout.inl P.u P.u
  let r := pushout.inr P.u P.u
  obtain ⟨z, rfl, rfl⟩ := (IsPushout.of_hasPushout ..).exists_prime eq
  let g := algebraMap L z.asIdeal.ResidueField
  let f (h : P.C ⟶ L) := g.comp h.hom.toRingHom
  have ker h : kernel (f h) = primeMap h z := by
    rw [kernel_comp, show kernel g = z from PrimeSpectrum.ext
      (Ideal.ker_algebraMap_residueField _)]
    rfl
  have step c : f l (P.u.hom c) = f r (P.u.hom c) :=
    congrArg g (congrArg (·.hom c) (show P.u ≫ l = P.u ≫ r from pushout.condition))
  suffices f l = f r by rw [← ker l, ← ker r, this]
  refine P.sepOver _ _ ?_ (RingHom.ext fun c => step _) (step _)
  rw [kernel_comp, ker]
  rw [← primeMap_comp] at mem
  exact mem

lemma shrink (mem : kernel (a ≫ x).hom.toRingHom ∈ s) :
    ∃ d : box P.χ, (P.project ≫ x).hom d ≠ 0 ∧ Clears P.j (P.u.hom d) := by
  let := P.u.hom.toRingHom.toAlgebra
  have : Module.Finite (box P.χ) P.C := P.finite
  let R := Ideal.span {P.w}
  let p := kernel (P.j ≫ x).hom.toRingHom
  have nle : ¬ R.comap (algebraMap (box P.χ) P.C) ≤ (primeMap P.u p).asIdeal := by
    intro le
    obtain ⟨q, l, pr, eq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ _ le
    have eq' : p = ⟨q, pr⟩ := by
      refine P.inj_u (PrimeSpectrum.ext eq.symm) ?_
      rw [← P.base, Category.assoc, ← P.factor, Category.assoc] at mem
      exact mem
    exact P.avoids (show P.w ∈ p.asIdeal by
      rw [eq']
      exact l (Ideal.subset_span rfl))
  obtain ⟨d, hd, avoid⟩ := Set.not_subset.mp nle
  refine ⟨d, ?_, enlarges P.localIso (Ideal.mem_span_singleton.mp hd)⟩
  rw [← P.factor]
  exact avoid

lemma inj_project {d : box P.χ} (hd : Clears P.j (P.u.hom d))
    {p q : PrimeSpectrum B} (eq : primeMap P.project p = primeMap P.project q)
    (av : d ∉ (primeMap P.project p).asIdeal)
    (mem : primeMap (into P.χ) (primeMap P.project p) ∈ s) : p = q := by
  rw [← P.factor, primeMap_comp] at eq mem av
  exact captures hd (P.inj_u eq mem) av

end Capsule

private lemma extends_map {j : A ⟶ B} {r : A} (h : Clears j r)
    (f : A ⟶ V) (unit : IsUnit (f.hom r)) :
    ∃ g, j ≫ g = f := by
  have := h.iso
  refine ⟨toAway (j r) ≫ inv (awayMap j r) ≫ liftAway _ _ unit, ?_⟩
  rw [← Category.assoc, ← toAway_awayMap, Category.assoc, IsIso.hom_inv_id_assoc,
    toAway_liftAway]

private lemma extends_unique [IsDomain V] {j : A ⟶ B} {r : A} (h : Clears j r)
    {f : A ⟶ V} (ne : f.hom r ≠ 0)
    {g g' : B ⟶ V} (e : j ≫ g = f) (e' : j ≫ g' = f) : g = g' := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun b => ?_)
  obtain ⟨a, n, eq⟩ := h.clears b
  have aux (g : B ⟶ V) (e : j ≫ g = f) :
      f.hom r ^ n * g.hom b = f.hom a := by
    rw [← e]
    change g.hom (j.hom r) ^ n * _ = g.hom (j.hom a)
    rw [eq, map_mul, map_pow]
  exact mul_left_cancel₀ (pow_ne_zero _ ne) ((aux g e).trans (aux g' e').symm)

lemma Capsule.lift {ρ : Type} {a : A ⟶ B} {x : B ⟶ CommAlgCat.of k k}
    {s : Set (PrimeSpectrum A)} {t : A} {v : ρ → B} (P : Capsule a x s t v)
    {d : box P.χ} (hd : Clears P.j (P.u.hom d))
    [IsDomain V] [IsIntegrallyClosed V] (f : box P.χ ⟶ V)
    (unit : IsUnit (f.hom d)) (ne : f.hom ((into P.χ).hom P.Δ) ≠ 0) :
    ∃! g, P.project ≫ g = f := by
  let K := CommAlgCat.of k (FractionRing V)
  let i := Envelope.base V K
  have inj : Injective i.hom := IsFractionRing.injective V _
  obtain ⟨g, hg⟩ := extends_map P.clear (f ≫ i)
    (show IsUnit (i.hom _) from isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ inj).mpr ne))
  let := P.u.hom.toRingHom.toAlgebra
  have : Module.Finite (box P.χ) P.C := P.finite
  let h := P.j ≫ g
  have hh : f ≫ i = P.u ≫ h := by rw [← Category.assoc, P.factor, hg]
  let H := h.hom.codRestrict i.hom.range fun c =>
    IsIntegrallyClosed.algebraMap_eq_of_integral (IsIntegral.map_of_comp_eq
      f.hom.toRingHom h.hom.toRingHom (congrArg (·.hom.toRingHom) hh)
      (IsIntegral.of_finite (box P.χ) c))
  let e := AlgEquiv.ofInjective i.hom inj
  let j : P.C ⟶ V := CommAlgCat.ofHom (e.symm.toAlgHom.comp H)
  have eq : P.u ≫ j = f := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun b => inj ?_)
    have w : i.hom (j.hom (P.u.hom b)) = h.hom (P.u.hom b) :=
      congrArg Subtype.val (e.apply_symm_apply (H (P.u.hom b)))
    exact w.trans (congrArg (·.hom b) hh.symm)
  obtain ⟨r, hr⟩ := extends_map hd j
    (show IsUnit ((P.u ≫ j).hom d) by rw [eq]; exact unit)
  have fac : P.project ≫ r = f := by rw [← P.factor, Category.assoc, hr, eq]
  exact ⟨r, fac, fun _ h => extends_unique P.clear ne h fac⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
