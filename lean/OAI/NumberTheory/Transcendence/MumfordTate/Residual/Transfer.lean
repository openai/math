module

public import OAI.NumberTheory.Transcendence.MumfordTate.E.BaseDefs
import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates
import OAI.NumberTheory.Transcendence.Groups.Affine.Basic
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Transferring finite separation tests

We test whether a matrix group contains `d` elements with mutual ratios
avoiding a fixed locus (given by integral linear polynomials). In particular,
whether some orbit has at least `d` points. Using E's residual equations
property, we show the test on the residual image eventually returns the
same result as on the characteristic zero algebraic group.

This is the residual interpolation argument of Paper 1, phrased in
terms of witnessing *separation* rather than excluding coincidence of outputs.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Residual
open Matrix MvPolynomial Filter Groups

variable {n : Type} [DecidableEq n] [Fintype n]
  {R S : Type} [CommRing R] [CommRing S]

open PrimeSpectrum

public theorem primes_gt (n : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, n < p.val := by
  have : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  exact this.eventually (eventually_gt_atTop _)

/-- Spread a witness, retaining one nonvanishing. -/
private theorem specialize [IsDomain R] [CharZero R] [Algebra.FiniteType ℤ R]
    (x : R) (hx : x ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ∃ (k : Type) (_ : Field k)
      (_ : CharP k p.val) (f : R →+* k), f x ≠ 0 := by
  have : Algebra.FinitePresentation ℤ R :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let generic : PrimeSpectrum R := ⟨⊥, inferInstance⟩
  let a := algebraMap ℤ R
  have hi : PrimeSpectrum.comap a '' (basicOpen x : Set (PrimeSpectrum R)) ∈
      nhds (PrimeSpectrum.comap a generic) :=
    (isOpenMap_comap_of_hasGoingDown_of_finitePresentation _
       (basicOpen x).isOpen).mem_nhds
      ⟨generic, (mem_basicOpen x generic).mpr (show x ∉ (⊥ : Ideal R) from hx), rfl⟩
  obtain ⟨_, ⟨_, ⟨d, rfl⟩, rfl⟩, hd, hh⟩ := isBasis_basic_opens.mem_nhds_iff.mp hi
  have hd' : d ≠ 0 := fun hz => (mem_basicOpen _ _).mp hd (by rw [hz]; exact Ideal.zero_mem _)
  filter_upwards [primes_gt d.natAbs] with p hp
  let P : PrimeSpectrum ℤ := ⟨RingHom.ker (Int.castRingHom (ZMod p.val)), RingHom.ker_isPrime _⟩
  have hm : P ∈ basicOpen d := by
    refine (mem_basicOpen _ _).mpr ?_
    show d ∉ RingHom.ker _
    rw [RingHom.mem_ker, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact fun h => hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hd') h)
  obtain ⟨y, hy, hyP⟩ := hh hm
  refine ⟨y.asIdeal.ResidueField, inferInstance, ⟨?_⟩, algebraMap R _, ?_⟩
  · intro m
    calc
      (m : y.asIdeal.ResidueField) = 0 ↔ (m : R) ∈ y.asIdeal := by
        rw [← Ideal.algebraMap_residueField_eq_zero, map_natCast]
      _ ↔ (m : ℤ) ∈ P.asIdeal := by
        rw [← hyP, comap_asIdeal, Ideal.mem_comap, map_natCast]
      _ ↔ _ := by
        rw [show P.asIdeal = _ from rfl, RingHom.mem_ker, map_natCast,
          CharP.cast_eq_zero_iff _ p.val]
  · rwa [Ne, Ideal.algebraMap_residueField_eq_zero, ← mem_basicOpen]

/-! ## Replace entries of a witnessing tuple, one point at a time -/

variable {ι σ : Type}

private def Bounded (Q : MvPolynomial σ ℤ) (b : ℕ) : Prop :=
  ∀ (k τ : Type) [Field k] (g : σ → MvPolynomial τ k),
    (∀ i, totalDegree (g i) ≤ 1) →
    totalDegree (eval₂Hom (C.comp (Int.castRingHom k)) g Q) ≤ b

private theorem bounded (Q : MvPolynomial σ ℤ) : ∃ b, Bounded Q b := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun k τ _ g _ => ?_⟩
    rw [eval₂Hom_C, RingHom.comp_apply, totalDegree_C]
  | add _ _ hp hq =>
    obtain ⟨b, hb⟩ := hp
    obtain ⟨d, hd⟩ := hq
    refine ⟨max b d, fun k τ _ g hg => ?_⟩
    rw [map_add]
    exact (totalDegree_add ..).trans (max_le_max (hb _ _ g hg) (hd _ _ g hg))
  | mul_X _ i hp =>
    obtain ⟨b, hb⟩ := hp
    refine ⟨b+1, fun k τ _ g hg => ?_⟩
    rw [_root_.map_mul, eval₂Hom_X']
    exact (totalDegree_mul ..).trans (Nat.add_le_add (hb _ _ g hg) (hg i))

/-- Has a tuple of points where the test polynomial doesn't vanish. -/
private def Witness (Q : MvPolynomial (ι × σ) ℤ)
    (s : Set (σ → R)) : Prop :=
  ∃ x : ι → σ → R, (∀ i, x i ∈ s) ∧ eval₂Hom (Int.castRingHom R) (Function.uncurry x) Q ≠ 0

private theorem Witness.move [Finite ι] {k : Type} [Field k]
    {Q : MvPolynomial (ι × σ) ℤ} {s t : Set (σ → k)} (h : Witness Q s)
    {b : ℕ} (hb : Bounded Q b)
    (det : ∀ f : MvPolynomial σ k, totalDegree f ≤ b →
      (∀ x ∈ t, eval x f = 0) → ∀ x ∈ s, eval x f = 0) :
    Witness Q t := by
  classical
  let := Fintype.ofFinite ι
  let c := Int.castRingHom k
  suffices ∀ I : Finset ι, ∃ x : ι → σ → k,
      (∀ i, x i ∈ if i ∈ I then t else s) ∧
      eval₂Hom c (Function.uncurry x) Q ≠ 0 by
    simpa only [Witness, Finset.mem_univ, ite_true] using this Finset.univ
  intro I; induction I using Finset.induction_on with
  | empty => simpa [Witness] using h
  | @insert i I hi ih =>
    obtain ⟨x, hx, hne⟩ := ih
    let g (a : ι × σ) : MvPolynomial σ k :=
      if a.1 = i then X a.2 else C (x a.1 a.2)
    let f := eval₂Hom (C.comp c) g Q
    have bd : totalDegree f ≤ b := hb k σ g (fun a => by
      unfold g; split
      · exact (totalDegree_X _).le
      · rw [totalDegree_C]; exact Nat.zero_le _)
    have eq (y : σ → k) : eval y f =
        eval₂Hom c (Function.uncurry (Function.update x i y)) Q := by
      unfold f
      rw [map_eval₂Hom, Subsingleton.elim ((eval y).comp (C.comp c)) c]
      congr 2
      ext ⟨j,a⟩; by_cases hj : j = i <;> simp [g, hj]
    have hex : ∃ y ∈ t, eval y f ≠ 0 := by
      by_contra! hh
      have hu := det f bd hh (x i) (by simpa [hi] using hx i)
      rw [eq, Function.update_eq_self] at hu
      exact hne hu
    obtain ⟨y, hyt, hy⟩ := hex
    refine ⟨Function.update x i y, fun j => ?_, by rwa [← eq]⟩
    by_cases he : j = i
    · simpa [he] using hyt
    · simpa [he] using hx j

private theorem map_evalZ (Q : MvPolynomial σ ℤ) (x : σ → R) (f : R →+* S) :
    f (eval₂Hom (Int.castRingHom R) x Q) =
      eval₂Hom (Int.castRingHom S) (f ∘ x) Q := by
  rw [map_eval₂Hom, Subsingleton.elim (f.comp _) (Int.castRingHom S)]
  rfl

private def locus (s : Set (σ → ℂ)) (k : Type) [CommRing k] : Set (σ → k) :=
  { y | ∀ Q : MvPolynomial σ ℤ,
    (∀ x ∈ s, eval₂Hom (Int.castRingHom ℂ) x Q = 0) →
    eval₂Hom (Int.castRingHom k) y Q = 0 }

private theorem Witness.mod [Finite ι] [Finite σ]
    {Q : MvPolynomial (ι × σ) ℤ} {s : Set (σ → ℂ)} (hw : Witness Q s) :
    ∀ᶠ p : Nat.Primes in cofinite, ∃ (k : Type) (_ : Field k)
      (_ : CharP k p.val), Witness Q (locus s k) := by
  obtain ⟨x, hx, hne⟩ := hw
  let R := Algebra.adjoin ℤ (Set.range (Function.uncurry x))
  have : Algebra.FiniteType ℤ R :=
    R.fg_iff_finiteType.mp ⟨(Set.finite_range (Function.uncurry x)).toFinset, by simp [R]⟩
  let x' (i : ι) (j : σ) : R :=
    ⟨x i j, Algebra.subset_adjoin (Set.mem_range_self (i,j))⟩
  have hn' : eval₂Hom (Int.castRingHom R) (Function.uncurry x') Q ≠ 0 := by
    intro H
    apply hne
    have hm := congrArg R.val.toRingHom H
    rw [map_evalZ, map_zero] at hm
    exact hm
  filter_upwards [@specialize _ _ _ _ this _ hn'] with p hp
  obtain ⟨k,F,Ck,f,hf⟩ := hp
  rw [map_evalZ] at hf
  refine ⟨k, F, Ck, fun i => f ∘ x' i, ?_, hf⟩
  intro i P hP
  rw [← map_evalZ]
  suffices eval₂Hom (Int.castRingHom R) (x' i) P = 0 by rw [this, map_zero]
  apply Subtype.val_injective
  change R.val.toRingHom _ = 0
  rw [map_evalZ]
  exact hP (x i) (hx i)

/-! ## Apply E -/

public abbrev Test (ι n : Type) := MvPolynomial (ι × Bool × n × n) ℤ

@[expose] public def Test.val (Q : Test ι n) (g : ι → GL n R) : R :=
  eval₂Hom (Int.castRingHom _) (fun a => glEntries (g a.1) a.2) Q

@[expose] public def Test.Hit (Q : Test ι n) (G : Set (GL n R)) : Prop :=
  ∃ g : ι → GL n R, (∀ i, g i ∈ G) ∧ Q.val g ≠ 0

variable {Γ : Type} [Group Γ] {ρ : Γ →* GL n ZHat} {Q : Test ι n}

private theorem hit_iff {G : Set (GL n R)} :
    Q.Hit G ↔ Witness Q (glEntries '' G) := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨fun i => glEntries (g i), fun i => ⟨_, hg i, rfl⟩, h⟩
  · rintro ⟨x, hx, h⟩
    choose g hg h' using hx
    obtain rfl : x = fun i => glEntries (g i) := (funext h').symm
    exact ⟨g, hg, h⟩

private theorem map_val {g : ι → GL n R} {h : ι → GL n S}
    (f : R →+* S) (eq : ∀ i, GeneralLinearGroup.map f (g i) = h i) :
    f (Q.val g) = Q.val h := by
  rw [Test.val, Test.val, map_evalZ]
  congr 2
  funext a
  rw [← eq, glEntries_map]; rfl

/-- The easy direction: lift residual witnesses to ℤ_p, then ℂ.
No need to exclude any primes. -/
public theorem hit_of_residual {p : Nat.Primes}
    (h : Q.Hit (Set.range (E.residualRep ρ p (ZMod p.val)))) :
    Q.Hit (E.piGroup ρ : Set (GL n ℂ)) := by
  obtain ⟨g, hg, hne⟩ := h
  choose σ hσ using hg
  let g' i := GeneralLinearGroup.map (ZHat.proj p) (ρ (σ i))
  refine ⟨_, fun i => E.realize_mem_piGroup ρ p (σ i), ?_⟩
  rw [← map_val (g := g') (h := fun i => realize ρ p (σ i))
        (Arith.Local.stdEmbInt p.val) (fun i => rfl),
    Ne, map_eq_zero_iff _ (Arith.Local.stdEmbInt_injective _)]
  intro he
  rw [← map_val (g := g') ((ZMod.castHom (dvd_refl p.val) _).comp PadicInt.toZMod)
     (fun i => hσ i), he, map_zero] at hne
  exact hne rfl

private theorem hit_down {p : Nat.Primes} {k : Type} [Field k] [CharP k p.val]
    (h : Q.Hit (Set.range (E.residualRep ρ p k))) :
    Q.Hit (Set.range (E.residualRep ρ p (ZMod p.val))) := by
  obtain ⟨g, hg, hne⟩ := h
  choose σ hσ using hg
  let g' i := E.residualRep ρ p (ZMod p.val) (σ i)
  refine ⟨g', fun i => ⟨σ i,rfl⟩, fun he => hne ?_⟩
  rw [← map_val (g := g') (ZMod.castHom (dvd_refl p.val) k) ?_, he, map_zero]
  intro i
  rw [← hσ]
  ext a b
  exact congrArg _ (show ZMod.castHom (dvd_refl p.val) (ZMod p.val) _ = _
    from congrArg (fun f : ZMod p.val →+* ZMod p.val => f _) (Subsingleton.elim _ (RingHom.id _)))

/-- Transfer of finite polynomial nonvanishing patterns. -/
public theorem eventually_hit_residual [Finite ι] (hc : E.Conclusion ρ)
    (h : Q.Hit (E.piGroup ρ : Set (GL n ℂ))) :
    ∀ᶠ p : Nat.Primes in cofinite, Q.Hit (Set.range (E.residualRep ρ p (ZMod p.val))) := by
  obtain ⟨b, hb⟩ := bounded Q
  obtain ⟨d, l, hl⟩ := hc.equations b
  filter_upwards [(hit_iff.mp h).mod, primes_gt d] with p hp hp'
  obtain ⟨k,F,Ck,hm⟩ := hp
  apply hit_down (k := k)
  rw [hit_iff]
  refine hm.move hb ?_
  intro f bd hf x hx
  have hzero := hl.residual p (fun e => hp'.not_ge (Nat.le_of_dvd hl.d_pos e))
    k f bd (fun γ => hf _ ⟨_, ⟨γ,rfl⟩, rfl⟩)
  change f ∈ RingHom.ker (eval x)
  refine Ideal.map_le_iff_le_comap.mpr ?_ hzero
  intro P hP
  rw [Ideal.mem_comap, RingHom.mem_ker, eval_map]
  refine hx P ?_
  rintro _ ⟨g,hg,rfl⟩
  exact hP g hg

/-- Also tests on the characteristic zero group may be performed
on a Zariski dense set. -/
public theorem hit_closure [Finite ι] {s : Set (GL n ℂ)} :
    Q.Hit (zClosure s) ↔ Q.Hit s := by
  constructor
  · rw [hit_iff, hit_iff]
    obtain ⟨b, hb⟩ := bounded Q
    intro h
    refine h.move hb ?_
    rintro f _ hf _ ⟨g, hg, rfl⟩
    have hr : Regular (fun g => eval (glEntries g) f) :=
      regular_GL_iff.mpr ⟨f, fun _ => rfl⟩
    exact zClosure_minimal (fun x hx => hf _ ⟨x,hx,rfl⟩)
      hr.zClosed_eq_zero hg
  · rintro ⟨g,hg,h⟩
    exact ⟨g, fun i => subset_zClosure (hg i), h⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Residual
