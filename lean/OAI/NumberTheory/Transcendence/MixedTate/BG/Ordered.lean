module

public import OAI.NumberTheory.Transcendence.MixedTate.BG.Locate
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Etale.StandardEtale

/-! # Ordered splitting algebras

Splitting a separable monic polynomial over a nonzero ring is represented by an
étale algebra. Permuting the roots gives the splitting of a Galois cover.

Using them we give an explicit refinement of an arbitrary étale neighbour-
hood in terms of the strategy `Reaches` needed in the affine Brown-Gersten
argument in `Locate`, thus completing `Vanishing`.

Let a point p of Spec R lie in the image of Spec S → Spec R étale; take
a standard étale chart P over p. Over the residue field the chart has a
solution in some extension field. Its minimal polynomial gives a "seed":
a positive-degree monic separable polynomial whose roots solve the chart.
Lift the seed to a monic polynomial H over R, shrinking around p; insist
also that H is separable (invert resultant). Take the Galois cover ordering
its roots. Above p the chart P has an approximate solution b: a solution mod
the point (first root). The error term P.f(b) cuts out a principal closed
subscheme along which there is a Nisnevich neighbourhood solving P.
This gives all three kinds of move.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.BG

open Function Polynomial
open scoped TensorProduct

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {f : R →+* S} {n : ℕ}

def Based (f : R →+* S) (n : ℕ) : Prop :=
  letI := f.toAlgebra
  Nonempty (Module.Basis (Fin n) R S)

theorem based_alg [Algebra R S] :
    Based (algebraMap R S) n ↔ Nonempty (Module.Basis (Fin n) R S) := by
  unfold Based
  rw [toAlgebra_algebraMap]

theorem based_id (R : Type) [CommRing R] : Based (RingHom.id R) 1 :=
  (based_alg (R := R) (S := R)).mpr ⟨.singleton ..⟩

theorem Based.trans {g : S →+* T} {m : ℕ} (b : Based f n) (c : Based g m) :
    Based (g.comp f) (n*m) := by
  algebraize [f, g, g.comp f]
  obtain ⟨b⟩ : Nonempty (Module.Basis _ R S) := b
  obtain ⟨c⟩ : Nonempty (Module.Basis _ S T) := c
  exact ⟨(b.smulTower c).reindex finProdFinEquiv⟩

theorem Based.inj (b : Based f n) (pos : 0 < n) : Injective f := by
  let := f.toAlgebra
  obtain ⟨b⟩ : Nonempty (Module.Basis _ R S) := b
  let i : Fin n := ⟨0, pos⟩
  intro a c h
  have e : a • b i = c • b i := (Algebra.smul_def _ _).trans
    ((congrArg (· * b i) h).trans (Algebra.smul_def _ _).symm)
  simpa using congrArg (fun x => b.repr x i) e

variable {p : R[X]}

theorem based_root (m : p.Monic) : Based (AdjoinRoot.of p) p.natDegree :=
  (based_alg (S := AdjoinRoot p)).mpr ⟨AdjoinRoot.powerBasisAux' m⟩

theorem et_root (m : p.Monic) (s : p.Separable) : (AdjoinRoot.of p).Etale := by
  rw [← AdjoinRoot.algebraMap_eq, RingHom.etale_algebraMap]
  obtain ⟨a, b, h⟩ := s
  let P : StandardEtalePair R :=
    ⟨p, m, 1, b, a, 0, by rw [pow_zero, add_comm, mul_comm p, mul_comm _ b]; exact h⟩
  have z : IsUnit (AdjoinRoot.mk P.f P.g) := isUnit_one.map _
  exact Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atUnit _ _ _ z).symm.restrictScalars R))

/-- Ordered product of linear factors. -/
def linear (x : Fin n → S) : S[X] := ∏ i, (X - C (x i))

theorem linear_map (x : Fin n → R) (f : R →+* S) :
    (linear x).map f = linear (f ∘ x) := by
  simp [linear, Polynomial.map_prod]

theorem linear_succ (x : Fin (n+1) → S) :
    linear x = (X - C (x 0)) * linear (x ∘ Fin.succ) :=
  Fin.prod_univ_succ (fun i => X - C (x i))

/-- A good universal splitting. -/
structure Ordered (p : R[X]) (f : R →+* S) (x : Fin n → S) : Prop where
  based : Based f n.factorial
  et : f.Etale
  split : p.map f = linear x
  lift {T : Type} [CommRing T] (u : R →+* T) (y : Fin n → T) (h : p.map u = linear y) :
    ∃ v : S →+* T, v.comp f = u ∧ ∀ i, v (x i) = y i
  uniq {T : Type} [CommRing T] {v w : S →+* T} :
    v.comp f = w.comp f → (∀ i, v (x i) = w (x i)) → v = w

theorem linear_root (x : Fin n → S) (i : Fin n) : (linear x).IsRoot (x i) :=
  dvd_iff_isRoot.mp (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

private theorem peel {q : (AdjoinRoot p)[X]}
    (e : p.map (AdjoinRoot.of p) = (X - C (AdjoinRoot.root p)) * q)
    {u : R →+* T} {y : Fin (n+1) → T} (h : p.map u = linear y) :
    ∃ v : AdjoinRoot p →+* T, v.comp (AdjoinRoot.of p) = u ∧
      v (AdjoinRoot.root p) = y 0 ∧ q.map v = linear (y ∘ Fin.succ) := by
  have z : p.eval₂ u (y 0) = 0 := by rw [← eval_map, h]; exact linear_root y 0
  let v := AdjoinRoot.lift u (y 0) z
  have c : v.comp (AdjoinRoot.of p) = u := AdjoinRoot.lift_comp_of ..
  have b : v (AdjoinRoot.root p) = y 0 := AdjoinRoot.lift_root ..
  refine ⟨v, c, b, (monic_X_sub_C (y 0)).isRegular.1 ?_⟩
  have w := congrArg (Polynomial.map v) e.symm
  rwa [map_map, c, h, linear_succ, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, b] at w

private theorem ordered_succ (m : p.Monic) (s : p.Separable) (d : p.natDegree = n+1)
    {q : (AdjoinRoot p)[X]} (e : p.map (AdjoinRoot.of p) = (X - C (AdjoinRoot.root p)) * q)
    {g : AdjoinRoot p →+* S} {x : Fin n → S} (o : Ordered q g x) :
    Ordered p (g.comp (AdjoinRoot.of p)) (Fin.cons (g (AdjoinRoot.root p)) x) where
  based := (d ▸ based_root m : Based _ (n+1)).trans o.based
  et := et_trans (et_root m s) o.et
  split := by
    rw [← map_map, e, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C,
      o.split, linear_succ, Fin.cons_zero]
    rw [show (Fin.cons (g (AdjoinRoot.root p)) x : Fin (n+1) → S) ∘ Fin.succ = x from
      funext (fun _ => Fin.cons_succ ..)]
  lift u y h := by
    obtain ⟨v, c, b, l⟩ := peel e h
    obtain ⟨w, c', a⟩ := o.lift _ _ l
    refine ⟨w, by rw [← RingHom.comp_assoc, c', c], ?_⟩
    intro i
    cases i using Fin.cases
    · rw [Fin.cons_zero, ← RingHom.comp_apply, c', b]
    · rw [Fin.cons_succ, a, comp_apply]
  uniq c a := by
    apply o.uniq
    · apply AdjoinRoot.ringHom_ext
      · rw [RingHom.comp_assoc, RingHom.comp_assoc, c]
      · simpa only [RingHom.comp_apply, Fin.cons_zero] using a 0
    · intro i; simpa only [Fin.cons_succ] using a i.succ

theorem exists_ordered [Nontrivial R] (m : p.Monic) (s : p.Separable) (d : p.natDegree = n) :
    ∃ (S : Type) (_ : CommRing S) (f : R →+* S) (x : Fin n → S), Ordered p f x := by
  induction n generalizing R with
  | zero =>
    refine ⟨R, inferInstance, RingHom.id R, Fin.elim0,
      based_id R, et_id R, ?_, fun u _ _ => ⟨u, rfl, fun i => i.elim0⟩, fun h _ => h⟩
    simp [m.natDegree_eq_zero.mp d, linear]
  | succ n ih =>
    have : Nontrivial (AdjoinRoot p) := ((based_root m).inj (by omega)).nontrivial
    obtain ⟨q, e⟩ := dvd_iff_isRoot.mpr (AdjoinRoot.isRoot_root p)
    have a := monic_X_sub_C (AdjoinRoot.root p)
    have b : q.Monic := a.of_mul_monic_left (by rw [← e]; exact m.map _)
    have t : q.Separable := (s.map (f := AdjoinRoot.of p)).of_dvd (by rw [e]; exact dvd_mul_left ..)
    have l := m.natDegree_map (AdjoinRoot.of p)
    rw [e, a.natDegree_mul b, natDegree_X_sub_C] at l
    obtain ⟨S, _, g, x, o⟩ := ih b t (by omega)
    exact ⟨_, inferInstance, _, _, ordered_succ m s d e o⟩

theorem linear_diff {x : Fin n → S} (s : (linear x).Separable) {i j : Fin n} (h : i ≠ j) :
    IsUnit (x i - x j) := by
  have d : (X - C (x i)) * (X - C (x j)) ∣ linear x := by
    simpa [h, linear] using (Finset.prod_dvd_prod_of_subset
      (f := fun k => X - C (x k)) _ _ (Finset.subset_univ {i, j}))
  have := (s.of_dvd d).isCoprime.map (evalRingHom (x i))
  simpa [isCoprime_zero_left] using this

variable {I : Type} [Fintype I]

/-- Finite interpolation over any ring. -/
theorem surj_of_interpolating [Algebra S T] (l : T →ₐ[S] (I → S))
    (h : Pairwise fun i j => ∃ x, IsUnit (l x i - l x j)) :
    Surjective l := by
  classical
  have const (a : S) (i : I) : l (algebraMap S T a) i = a := by rw [l.commutes]; rfl
  have pair (i j : I) : ∃ x, l x i = 1 ∧ (i ≠ j → l x j = 0) := by
    by_cases n : i = j
    · exact ⟨1, by simp, fun b => (b n).elim⟩
    obtain ⟨x, u⟩ := h n
    refine ⟨(x - algebraMap S T (l x j)) * algebraMap S T ↑(u.unit⁻¹), ?_, fun _ => ?_⟩ <;>
      rw [map_mul, map_sub, Pi.mul_apply, Pi.sub_apply, const, const]
    · exact u.unit.mul_inv
    · rw [sub_self, zero_mul]
  have single (i : I) (a : S) : ∃ x, l x = Pi.single i a := by
    choose y e z using pair i
    refine ⟨algebraMap S T a * ∏ j, y j, _root_.funext fun j => ?_⟩
    rw [map_mul, _root_.map_prod, Pi.mul_apply, const, Finset.prod_apply, Pi.single_apply]
    split
    · subst j; simp [e]
    · rename_i n
      rw [Finset.prod_eq_zero (f := fun k => l (y k) j) (Finset.mem_univ j) (z j (Ne.symm n)), mul_zero]
  intro y
  choose x e using fun i => single i (y i)
  exact ⟨∑ i, x i, by ext; simp [Finset.sum_apply, e, Pi.single_apply]⟩

private theorem inj_of_basis [Algebra S T] (l : T →ₐ[S] (I → S))
    (b : Module.Basis I S T) (s : Surjective l) : Injective l := by
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  have i := Module.End.injective_of_surjective S T
    (f := b.equivFun.symm.toLinearMap.comp l.toLinearMap) (b.equivFun.symm.surjective.comp s)
  exact fun _ _ e => i (congrArg b.equivFun.symm e)

theorem freeSplit_of_interp [Algebra R S] (b : Module.Basis I R S)
    (σ : I → S →+* S) (base : ∀ i, (σ i).comp (algebraMap R S) = algebraMap R S)
    (h : Pairwise fun i j => ∃ x, IsUnit (σ i x - σ j x)) : FreeSplit R σ where
  free := .of_basis b
  finite := .of_basis b
  split := by
    let l : S ⊗[R] S →ₐ[S] (I → S) := AlgHom.pi fun i =>
      Algebra.TensorProduct.lift (AlgHom.id S S)
        ⟨σ i, RingHom.congr_fun (base i)⟩ (fun _ _ => Commute.all ..)
    have e (a b : S) (i : I) : l (a ⊗ₜ b) i = a * σ i b :=
      (AlgHom.pi_apply ..).trans (Algebra.TensorProduct.lift_tmul ..)
    have s : Surjective l := surj_of_interpolating _ fun i j n => by
      obtain ⟨x, u⟩ := h n
      exact ⟨1 ⊗ₜ x, by simpa [e]⟩
    exact ⟨AlgEquiv.ofBijective l ⟨inj_of_basis l (b.baseChange S) s, s⟩, e⟩

variable {x : Fin n → S}

theorem linear_perm (x : Fin n → S) (e : Equiv.Perm (Fin n)) :
    linear (x ∘ e) = linear x :=
  Equiv.prod_comp e (fun i => X - C (x i))

theorem Ordered.isGal (o : Ordered p f x) (s : p.Separable) : IsGal f := by
  choose σ base perm using fun e => o.lift f _ (o.split.trans (linear_perm x e).symm)
  refine ⟨_, inferInstance, inferInstance, σ, o.et, o.based.inj n.factorial_pos, base, ?_, ?_⟩
  · intro i
    exact ⟨Equiv.mulLeft i, fun j => o.uniq (by rw [RingHom.comp_assoc, base, base, base])
      fun k => by
        rw [RingHom.comp_apply, perm, comp_apply, perm, perm]
        rfl⟩
  · let := f.toAlgebra
    obtain ⟨b⟩ : Nonempty (Module.Basis _ R S) := o.based
    let e : Fin n.factorial ≃ Equiv.Perm (Fin n) :=
      Fintype.equivOfCardEq (by simp [Fintype.card_perm])
    refine freeSplit_of_interp (b.reindex e) σ base fun i j h => ?_
    obtain ⟨k, hk⟩ : ∃ k, i k ≠ j k := not_forall.mp fun z => h (Equiv.ext z)
    exact ⟨x k, by rw [perm, perm]; exact linear_diff (o.split ▸ s.map) hk⟩

theorem Ordered.robust (o : Ordered p f x) (m : p.Monic) (s : p.Separable)
    (d : p.natDegree = n) : Robust f := by
  intro T _ _ u
  obtain ⟨D, _, v, y, t⟩ := exists_ordered (m.map u) s.map ((m.natDegree_map u).trans d)
  obtain ⟨j, e, _⟩ := o.lift (v.comp u) y (by rw [← map_map, t.split])
  exact ⟨_, inferInstance, v, j, t.isGal s.map, e.symm⟩

theorem robust_root [Nontrivial R] (m : p.Monic) (s : p.Separable) (d : 0 < p.natDegree) :
    ∃ (S : Type) (_ : CommRing S) (f : R →+* S) (x : S),
      f.Etale ∧ Robust f ∧ p.eval₂ f x = 0 := by
  obtain ⟨S, _, f, y, o⟩ := exists_ordered m s rfl
  exact ⟨_, inferInstance, f, y ⟨0, d⟩, o.et, o.robust m s rfl,
    by rw [← eval_map, o.split]; exact linear_root ..⟩

/-! ## Refining étale neighbourhoods by the allowed moves -/

namespace Refine

variable {P : StandardEtalePair R} {u : R →+* T}

/-- A solution to a standard étale equation. -/
def Sol (P : StandardEtalePair R) (f : R →+* S) (a : S) : Prop :=
  P.f.eval₂ f a = 0 ∧ IsUnit (P.g.eval₂ f a)

theorem sol_root (P : StandardEtalePair R) : Sol P (algebraMap R P.Ring) P.X :=
  P.hasMap_X

theorem Sol.lift {a : S} (s : Sol P f a) :
    ∃ v : P.Ring →+* S, v.comp (algebraMap R P.Ring) = f ∧ v P.X = a := by
  let := f.toAlgebra
  exact ⟨(P.lift a s).toRingHom, RingHom.ext (P.lift a s).commutes, P.lift_X a s⟩

theorem sol_ext {g h : P.Ring →+* S}
    (c : g.comp (algebraMap R P.Ring) = h.comp (algebraMap R P.Ring))
    (e : g P.X = h P.X) : g = h := by
  let := (h.comp (algebraMap R P.Ring)).toAlgebra
  have : (⟨g, RingHom.congr_fun c⟩ : P.Ring →ₐ[R] S) = ⟨h, fun _ => rfl⟩ :=
    StandardEtalePair.hom_ext e
  exact congrArg AlgHom.toRingHom this

theorem Sol.map {a : S} (s : Sol P f a) (g : S →+* T) :
    Sol P (g.comp f) (g a) := by
  rw [Sol, ← hom_eval₂, ← hom_eval₂, s.1, map_zero]
  exact ⟨rfl, s.2.map g⟩

theorem sol_map_iff (g : S →+* T) (a : T) :
    Sol (P.map f) g a ↔ Sol P (g.comp f) a := by
  change (P.f.map f |>.eval₂ g a) = 0 ∧ IsUnit ((P.g.map f).eval₂ g a) ↔ _
  rw [eval₂_map, eval₂_map, Sol]

/-- A standard étale equation suffices to factor through f. -/
def Chart (P : StandardEtalePair R) (f : R →+* S) : Prop :=
  ∀ {T : Type} [CommRing T] {u : R →+* T} {a : T}, Sol P u a → ∃ v : S →+* T, v.comp f = u

/-- Correcting an approximate solution. We impose one extra open
condition (invert a divided difference), to give uniqueness everywhere
along the error locus, not just infinitesimally. -/
theorem correct {b : R} (h : IsUnit (P.g.eval b)) :
    ∃ (D : Type) (_ : CommRing D) (j : R →+* D) (x : D),
      Nis (P.f.eval b) j ∧ Sol P j x := by
  obtain ⟨H, e⟩ := dvd_iff_isRoot.mpr
    (show (P.f - C (P.f.eval b)).IsRoot b by simp [IsRoot])
  have d : H.eval b = (derivative P.f).eval b := by
    simpa using congrArg (fun p => (derivative p).eval b) e.symm
  let i := algebraMap R P.Ring
  let z := H.eval₂ i P.X
  refine ⟨_, inferInstance, (toD z).comp i, _, ⟨et_trans ?_ (toD_et z), ?_⟩,
    (sol_root P).map _⟩
  · exact RingHom.etale_algebraMap.mpr inferInstance
  intro T _ g a
  have s : Sol P g (g b) := by
    rw [Sol, eval₂_at_apply, eval₂_at_apply]
    exact ⟨a, h.map g⟩
  obtain ⟨v, c, w⟩ := s.lift
  change v.comp i = g at c
  obtain ⟨l, t⟩ : ∃ l : Localization.Away z →+* T, l.comp (toD z) = v := viaD (by
    rw [show z = H.eval₂ i P.X from rfl, hom_eval₂, c, w, eval₂_at_apply, d, ← eval₂_at_apply]
    let := g.toAlgebra
    exact StandardEtalePair.HasMap.isUnit_derivative_f P s)
  refine ⟨l, by beta_reduce; rw [← RingHom.comp_assoc, t, c], fun m k => viaD_ext ?_⟩
  rw [t]
  let r := m.comp (toD z)
  have cr : r.comp i = g := k
  refine sol_ext (cr.trans c.symm) ?_
  rw [w]
  let x := r P.X
  have sx : Sol P g x := cr ▸ (sol_root P).map r
  have ur : IsUnit (H.eval₂ g x) := by
    have hz : IsUnit (r (H.eval₂ i P.X)) := (toD_unit z).map m
    rwa [hom_eval₂, cr] at hz
  apply sub_eq_zero.mp
  apply ur.mul_left_inj.mp
  have t := congrArg (eval₂ g x) e.symm
  rwa [eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, eval₂_sub, sx.1, eval₂_C, a,
    sub_self, ← zero_mul (H.eval₂ g x)] at t

theorem approx_final (c : Chart P f) {q : PrimeSpectrum T} {b : T}
    (m : P.f.eval₂ u b ∈ q.asIdeal) (n : P.g.eval₂ u b ∉ q.asIdeal) :
    Reaches f u q := by
  let t := P.g.eval₂ u b
  apply Reaches.shrink t n
  rintro r rfl
  let l := toD t
  let w := l.comp u
  have e (p : R[X]) : (p.map w).eval (l b) = l (p.eval₂ u b) := by rw [eval_map, hom_eval₂]
  obtain ⟨D, _, j, x, nis, s⟩ := correct (P := P.map w) (b := l b)
    ((e P.g).symm ▸ toD_unit t)
  obtain ⟨v, h⟩ := c ((sol_map_iff ..).mp s)
  exact .final _ ((e P.f).symm ▸ m) _ nis v h

abbrev κ (q : PrimeSpectrum R) := q.asIdeal.ResidueField
abbrev res (q : PrimeSpectrum R) : R →+* κ q := algebraMap _ _

theorem res_zero (q : PrimeSpectrum R) (x : R) : res q x = 0 ↔ x ∈ q.asIdeal :=
  Ideal.algebraMap_residueField_eq_zero

theorem res_map {q : PrimeSpectrum R} {r : PrimeSpectrum S} (e : r.comap f = q) :
    ∃ l : κ q →+* κ r, l.comp (res q) = (res r).comp f := by
  subst q
  exact ⟨Ideal.ResidueField.map _ _ f rfl,
    RingHom.ext (Ideal.ResidueField.map_algebraMap _ _ f rfl)⟩

theorem res_nontrivial (q : PrimeSpectrum R) : Nontrivial R :=
  (res q).domain_nontrivial

/-- A useful factor (typically defined in the residue field). -/
structure Seed (P : StandardEtalePair R) (u : R →+* T) (h : T[X]) : Prop where
  monic : h.Monic
  sep : h.Separable
  pos : 0 < h.natDegree
  dvd : h ∣ P.f.map u
  copr : IsCoprime h (P.g.map u)

variable {h : T[X]}

theorem Seed.map (s : Seed P u h) [Nontrivial S] (j : T →+* S) :
    Seed P (j.comp u) (h.map j) where
  monic := s.monic.map _
  sep := s.sep.map
  pos := by rw [s.monic.natDegree_map]; exact s.pos
  dvd := by rw [← map_map]; exact map_dvd (mapRingHom j) s.dvd
  copr := by rw [← map_map]; exact s.copr.map (mapRingHom j)

theorem Seed.sol (s : Seed P u h) {b : T} (z : h.eval b = 0) : Sol P u b := by
  obtain ⟨l, w⟩ := s.dvd
  refine ⟨by rw [← eval_map, w, eval_mul, z, zero_mul], ?_⟩
  simpa [z, eval_map, isCoprime_zero_left] using s.copr.map (evalRingHom b)

theorem exists_seed {K L : Type} [Field K] [Field L] (i : R →+* K) (l : K →+* L)
    {x : L} (s : Sol P (l.comp i) x) : ∃ b, Seed P i b := by
  let := l.toAlgebra
  have hm : (P.map i).HasMap x := (sol_map_iff l x).mpr s
  have z : aeval x (P.f.map i) = 0 := hm.1
  have hx : IsIntegral K x := ⟨_, P.monic_f.map i, z⟩
  have c (p : K[X]) (hp : aeval x p ≠ 0) : IsCoprime (minpoly K x) p := by
    apply (minpoly.irreducible hx).coprime_iff_not_dvd.mpr
    rintro ⟨_, rfl⟩
    exact hp (by rw [_root_.map_mul, minpoly.aeval, zero_mul])
  have d := minpoly.dvd K x z
  have derr : IsUnit (aeval x (derivative (P.f.map i))) :=
    StandardEtalePair.HasMap.isUnit_derivative_f _ hm
  refine ⟨_, minpoly.monic hx, c _ ?_, minpoly.natDegree_pos hx, d, c _ hm.2.ne_zero⟩
  intro e
  obtain ⟨p, h⟩ := d
  exact derr.ne_zero (by rw [h, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, e]
                         simp)

def Planted (P : StandardEtalePair R) (u : R →+* T) (q : PrimeSpectrum T) (h : T[X]) :=
  Seed P ((res q).comp u) (h.map (res q))

variable {q : PrimeSpectrum T}

theorem Planted.map {r : PrimeSpectrum S} (s : Planted P u q h)
    (j : T →+* S) (e : r.comap j = q) : Planted P (j.comp u) r (h.map j) := by
  obtain ⟨l, c⟩ := res_map e
  have t := Seed.map s l
  rw [← RingHom.comp_assoc, map_map, c, RingHom.comp_assoc] at t
  rwa [Planted, map_map]

theorem rooted (c : Chart P f) (s : Planted P u q h) {b : T} (z : h.eval b = 0) :
    Reaches f u q := by
  obtain ⟨m, n⟩ := Seed.sol s (b := res q b) (by rw [eval_map, eval₂_at_apply, z, map_zero])
  apply approx_final c (b := b) <;> rw [← res_zero, hom_eval₂]
  exacts [m, n.ne_zero]

theorem reached_sep (c : Chart P f) (s : Planted P u q h) (m : h.Monic) (sep : h.Separable) :
    Reaches f u q := by
  have := res_nontrivial q
  obtain ⟨U, _, j, x, et, rob, z⟩ := robust_root m sep
    (lt_of_lt_of_eq (Seed.pos s) (m.natDegree_map _))
  exact .step _ et (.inl rob) fun r e => rooted c (s.map j e) ((eval_map j x).trans z)

theorem result_map [Nontrivial S] (m : p.Monic) (b : R[X]) :
    f (p.resultant b) = (p.map f).resultant (b.map f) := by
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (p := b) (f := f))
  rw [← resultant_map_map, ← m.natDegree_map f, e, resultant_add_right_deg _ _ _ _ _ le_rfl,
    (m.map f).coeff_natDegree, one_pow, one_mul]

theorem sep_map [Nontrivial S] (m : p.Monic) :
    IsUnit (f (p.resultant (derivative p))) ↔ (p.map f).Separable := by
  rw [result_map m, ← derivative_map, isUnit_resultant_iff_isCoprime (m.map f)]
  rfl

theorem reached_planted (c : Chart P f) (s : Planted P u q h) (m : h.Monic) : Reaches f u q := by
  let t := h.resultant (derivative h)
  have ne : t ∉ q.asIdeal := by
    rw [← res_zero]
    exact ((sep_map m).mpr (Seed.sep s)).ne_zero
  apply Reaches.shrink t ne
  intro r e
  have := res_nontrivial r
  exact reached_sep c (s.map _ e) (m.map _) ((sep_map m).mp (toD_unit t))

theorem lift_monic {b : S[X]} (m : b.Monic)
    (l : ∀ i < b.natDegree, ∃ x, f x = b.coeff i) :
    ∃ p : R[X], p.Monic ∧ p.map f = b := by
  choose! a ha using l
  let p := X ^ b.natDegree + ∑ i ∈ Finset.range b.natDegree, monomial i (a i)
  have c (i : ℕ) : p.coeff i = (if i = b.natDegree then 1 else 0) +
      if i < b.natDegree then a i else 0 := by
    simp [p, coeff_X_pow, coeff_monomial]
  let p' : MonicDegreeEq R b.natDegree :=
    ⟨p, by simp [c], fun i h => by simp [c, h.ne', h.not_gt]⟩
  refine ⟨p, p'.monic, Polynomial.ext fun i => ?_⟩
  rw [coeff_map, c]
  rcases lt_trichotomy i b.natDegree with h|rfl|h
  · simpa [h.ne, h] using ha i h
  · simp [m.coeff_natDegree]
  · simp [h.ne', h.not_gt, coeff_eq_zero_of_natDegree_lt h]

theorem res_surj (a : κ q) : ∃ x y, res q y ≠ 0 ∧ res q y * a = res q x := by
  have s : (res q).SurjectiveOnStalks := Ideal.surjectiveOnStalks_residueField _
  obtain ⟨x, y, c, n, m, e⟩ :=
    RingHom.surjectiveOnStalks_iff_forall_ideal.mp s ⊥ bot_ne_top a
  rw [mul_assoc] at e
  exact ⟨x, y, m, mul_left_cancel₀ n e⟩

theorem lift_res {b : (κ q)[X]} (m : b.Monic) :
    ∃ t ∉ q.asIdeal, ∃ (l : Localization.Away t →+* κ q)
        (h : (Localization.Away t)[X]), l.comp (toD t) = res q ∧ h.Monic ∧ h.map l = b := by
  choose x y n e using fun i => res_surj (b.coeff i)
  let t := ∏ i ∈ Finset.range b.natDegree, y i
  have ne : res q t ≠ 0 := by
    rw [show t = ∏ i ∈ _, y i from rfl, _root_.map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => n i
  obtain ⟨l, c⟩ := viaD (isUnit_iff_ne_zero.mpr ne)
  have lift (i : ℕ) (hi : i < b.natDegree) : ∃ a, l a = b.coeff i := by
    have d : y i ∣ t := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
    have u := isUnit_of_dvd_unit (map_dvd (toD t) d) (toD_unit t)
    obtain ⟨a, h⟩ : toD t (y i) ∣ toD t (x i) := u.dvd
    refine ⟨a, mul_left_cancel₀ (n i) ?_⟩
    rw [e, ← c, RingHom.comp_apply, RingHom.comp_apply, h, map_mul]
  obtain ⟨h, m', e'⟩ := lift_monic m lift
  exact ⟨t, (res_zero q t).not.mp ne, l, h, c, m', e'⟩

theorem reached_seed (c : Chart P f) {b : (κ q)[X]}
    (s : Seed P ((res q).comp u) b) : Reaches f u q := by
  obtain ⟨t, n, l, h, d, m, rfl⟩ := lift_res s.monic
  apply Reaches.shrink t n
  intro r e
  obtain ⟨g, w⟩ := res_map e
  apply reached_planted c _ m
  have a : g.comp l = res r := viaD_ext (by rw [RingHom.comp_assoc, d, w])
  have := s.map g
  rwa [map_map, a, ← RingHom.comp_assoc, w, RingHom.comp_assoc] at this

theorem chart_std [Algebra R T] (E : StandardEtalePresentation R T)
    (j : S →+* T) (d : j.comp f = algebraMap R T) :
    Chart E.P f := by
  intro U _ u a s
  obtain ⟨v, c, _⟩ := s.lift
  let e := E.equivRing
  have w : e.toRingHom.comp (algebraMap R T) = algebraMap R _ := RingHom.ext e.commutes
  refine ⟨v.comp (e.toRingHom.comp j), ?_⟩
  rw [RingHom.comp_assoc, RingHom.comp_assoc, d, w, c]

theorem refine : Refinement := by
  intro R S _ _ f et q
  algebraize [f]
  obtain ⟨t, n, ⟨⟨E⟩⟩⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) q.asIdeal
  obtain ⟨l, c⟩ := viaD (isUnit_iff_ne_zero.mpr ((res_zero q t).not.mpr n))
  obtain ⟨g, w⟩ := res_map (r := q) (f := f) rfl
  have d : (toD t).comp f = algebraMap R _ := (IsScalarTower.algebraMap_eq R S _).symm
  obtain ⟨b, s⟩ := exists_seed (res (q.comap f)) g (P := E.P) (x := l E.x) (by
    rw [w, ← c, RingHom.comp_assoc, d]
    exact Sol.map E.hasMap _)
  exact reached_seed (chart_std E _ d) s

end Refine

/-- Local acyclicity criterion for the rational étale site on smooth affines. -/
theorem Vanishing.assemblyStep : Vanishing := of_refinement Refine.refine

end OAI.NumberTheory.Transcendence.MixedTate.BG
