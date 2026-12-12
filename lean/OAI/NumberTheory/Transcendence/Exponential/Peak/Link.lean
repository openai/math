module

public import OAI.NumberTheory.Transcendence.Exponential.Peak.Paired
public import OAI.NumberTheory.Transcendence.Exponential.Peak.Basic
import OAI.NumberTheory.Transcendence.MixedTate.AV.FieldDescent

/-!
# Transports from a peak link

We prove `LinkFacts` (assembly step from `PeakGeometry`).

* Dagger derivative, by the dual-number definition: additivity from the
  group law, homogeneity from naturality.
* Étale pairing maps. Descent of division representatives using derivations
  (`FieldDescent`). We match representatives, check well-definedness, and
  obtain additive maps; compatibility to lift matrices to ℤ_ℓ.
* Grid match formula with the lattice carry (`IsEtMod.grid`).
-/

public section
noncomputable section

open AlgebraicGeometry DualNumber Matrix
open scoped DualNumber

namespace OAI.NumberTheory.Transcendence.Exponential.Peak

variable {p : ℕ} [Fact p.Prime]

namespace Dagger

variable {G H : AGp (Sp qbar)} {ρ : qbar →+* ℂ_[p]}
  (f : Dagger G H ρ)

@[expose] def hom : f.U →+ H.pt (Sp.pt ρ) :=
  .mk' (fun x => f.geo x) (fun x y => f.geo_add x.prop y.prop)

@[simp] lemma geo_zero : f.geo 0 = 0 := map_zero f.hom

lemma geo_nsmul (n : ℕ) {x} (hx : x ∈ f.U) : f.geo (n • x) = n • f.geo x :=
  map_nsmul f.hom n (⟨x, hx⟩ : f.U)

variable {A : Type} [CommRing A] [IsLocalRing A] [Algebra ℂ_[p] A] [FiniteDimensional ℂ_[p] A]

@[simp] lemma artin_zero : f.artin (A := A) 0 = 0 := by
  rw [← map_zero (lift G), f.artin_lift f.U.zero_mem, f.geo_zero, map_zero]

lemma artin_sum (π : A →ₐ[ℂ_[p]] ℂ_[p]) {ι : Type} (s : Finset ι)
    (x : ι → points G ρ A) (hx : ∀ i ∈ s, red G π (x i) ∈ f.U) :
    f.artin (∑ i ∈ s, x i) = ∑ i ∈ s, f.artin (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    rw [Finset.forall_mem_insert] at hx
    rw [Finset.sum_insert h, Finset.sum_insert h, f.artin_add π hx.1, ih hx.2]
    rw [map_sum]
    exact f.U.sum_mem hx.2

/-! ## Differential -/

attribute [local instance] Link.finiteDimensional_dual

abbrev dualπ (p : ℕ) [Fact p.Prime] : ℂ_[p][ε] →ₐ[ℂ_[p]] ℂ_[p] :=
  TrivSqZeroExt.fstHom _ _ _

lemma red_dualPt (v : G.Lie (Sp.pt ρ)) : red G (dualπ p) v.dualPt = 0 :=
  AGp.redDual_dualPt v

lemma dual_mem (v : G.Lie (Sp.pt ρ)) : red G (dualπ p) v.dualPt ∈ f.U :=
  red_dualPt v ▸ f.U.zero_mem

lemma artin_dualPt_red (v : G.Lie (Sp.pt ρ)) :
    H.redDual _ (f.artin v.dualPt) = 0 := by
  change red H (dualπ p) _ = _
  rw [f.red_artin _ (f.dual_mem v), red_dualPt, geo_zero]

@[expose] def d : G.Lie (Sp.pt ρ) →ₗ[ℂ_[p]] H.Lie (Sp.pt ρ) where
  toFun v := H.dlog _ (f.artin v.dualPt)
  map_add' x y := by rw [AGp.dualPt_add, f.artin_add _ (f.dual_mem x) (f.dual_mem y), map_add]
  map_smul' r x := by
    let s : ℂ_[p][ε] →ₐ[ℂ_[p]] ℂ_[p][ε] :=
      { AGp.dualScale r with commutes' := RingHom.congr_fun (AGp.dualScale_comp r) }
    rw [AGp.dualPt_smul]
    change H.dlog _ (f.artin (map G s _)) = _
    rw [f.artin_map _ _ (f.dual_mem x)]
    exact AGp.dlog_dualScale r _

lemma dualPt_d (v : G.Lie (Sp.pt ρ)) :
    (f.d v).dualPt = f.artin v.dualPt := by
  change (H.dlog _ _).dualPt = _
  rw [AGp.dualPt_dlog, f.artin_dualPt_red, map_zero, sub_zero]

end Dagger

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {ι κ : Type} [Fintype ι] [Fintype κ] {P : Peak K ι} {Q : Peak K κ}
  {ρ : qbar →+* ℂ_[p]}

namespace Link

omit [Fintype ι] in
private lemma existsUnique_linear_matrix {R : Type} [CommRing R]
    (f : (κ → R) →ₗ[R] (ι → R)) :
    ∃! T : Matrix κ ι R, ∀ v, Tᵀ *ᵥ v = f v := by
  classical
  refine ⟨(LinearMap.toMatrix' f)ᵀ, ?_, ?_⟩
  · intro v
    simp
  · intro T h
    rw [← transpose_transpose T]
    congr 1
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_toMatrix']
    exact LinearMap.ext h

theorem existsUnique_dr (L : Link P Q ρ) : ∃! D, L.IsDR D := by
  let a := (AGp.extendBasis (Sp.pt ρ) P.dGeom).equivFun
  let b := (AGp.extendBasis (Sp.pt ρ) Q.dGeom).equivFun
  let d := a.toLinearMap.comp (L.f.d.comp b.symm.toLinearMap)
  convert (existsUnique_linear_matrix d) using 1
  ext D
  refine forall_congr' fun v => ?_
  rw [dualVector, dualVector, ← Dagger.dualPt_d, AGp.dualPt_injective.eq_iff]
  change L.f.d (b.symm v) = a.symm _ ↔ _
  rw [← a.injective.eq_iff, a.apply_symm_apply, eq_comm]
  rfl

end Link

/-! ## Division coordinates over Cp -/

section

variable {n : ℕ} {x x' : ι → ZMod n} {a a' : P.geom.ratPt} {u u' : P.L}

omit [Fintype ι] in
lemma RepGeom.add (h : P.RepGeom x a u) (h' : P.RepGeom x' a' u') :
    P.RepGeom (x + x') (a + a') (u + u') := by
  rw [RepGeom, map_add]
  exact Rep.add h h'

variable [NeZero n]

omit [Fintype ι] in
lemma RepGeom.cast (h : P.RepGeom x a u) {m : ℕ} (d : m ∣ n) :
    P.RepGeom (ZMod.castHom d (ZMod m) ∘ x) ((n / m) • a) u := by
  rw [RepGeom, map_nsmul]
  exact Rep.cast h d

omit [Fintype ι] in
lemma RepGeom.equation (h : P.RepGeom x a u) : n • a = P.jGeom u :=
  P.geomPt.injective (by rw [map_nsmul, geomPt_jGeom]; exact Rep.equation h)

variable [PeakGeometry]

lemma RepGeom.eq_iff (h : P.RepGeom x a u) (h' : P.RepGeom x' a' u') :
    x = x' ↔ ∃ w, a' = a + P.jGeom w ∧ u' = u + n • w := by
  rw [Rep.eq_iff h h']
  refine exists_congr fun w => and_congr_left' ?_
  rw [← geomPt_jGeom, ← map_add, P.geomPt.injective.eq_iff]

omit [Fintype ι] in
lemma RepGeom.shift (h : P.RepGeom x a u) (w : P.L) :
    P.RepGeom x (a + P.jGeom w) (u + n • w) := by
  rw [RepGeom, map_add, geomPt_jGeom]
  exact Rep.shift h _

lemma repGeom_grid (P : Peak K ι) (x : ι → ZMod n) :
    P.RepGeom x (P.gridGeom x) (P.tag x) := by
  rw [RepGeom, geomPt_gridGeom]
  exact P.rep_grid x

lemma RepGeom.grid (h : P.RepGeom x a u) (hu : P.smallTag n u) :
    P.gridGeom x = a :=
  P.geomPt.injective (by rw [geomPt_gridGeom]; exact Rep.grid h hu)

omit [Fintype ι] in
lemma exists_repGeom (ha : n • a = P.jGeom u) :
    ∃ x : ι → ZMod n, P.RepGeom x a u :=
  ⟨_, rep_coord (by rw [← geomPt_jGeom, ← ha, map_nsmul])⟩

omit [Fintype ι] [PeakGeometry] in
lemma local_injective (P : Peak K ι) (ρ : qbar →+* ℂ_[p]) :
    Function.Injective (P.geom.ratMap (Sp.pt ρ)) := by
  rw [AGp.ratMap_sp]
  exact AGp.map_field_injective ..

omit [Fintype ι] in
lemma exists_local_repGeom {b : P.geom.pt (Sp.pt ρ)} (hb : n • b = P.jLocal ρ u) :
    ∃ (x : ι → ZMod n), ∃ a, P.RepGeom x a u ∧ P.geom.ratMap (Sp.pt ρ) a = b := by
  change n • b = P.geom.ratMap _ _ at hb
  obtain ⟨a, rfl⟩ : ∃ a, P.geom.ratMap (Sp.pt ρ) a = b := by
    rw [AGp.ratMap_sp] at hb ⊢
    exact AGp.exists_map_of_division _ _ b _ hb
  obtain ⟨x, h⟩ := exists_repGeom (a := a) (P.local_injective ρ ((map_nsmul ..).trans hb))
  exact ⟨x, a, h, rfl⟩

end

namespace Link

variable {n : ℕ} (L : Link P Q ρ)

@[expose] def ContainsGrid (n : ℕ) : Prop :=
  ∀ y : κ → ZMod n, Q.gridLocal ρ y ∈ L.f.U

/-- The match for one representative, with domain membership. -/
@[expose] def MatchRep (a : Q.geom.ratPt) (u : Q.L) (x : ι → ZMod n) : Prop :=
  Q.geom.ratMap (Sp.pt ρ) a ∈ L.f.U ∧
  ∃ b, P.RepGeom x b (L.lat u) ∧
    L.f.geo (Q.geom.ratMap (Sp.pt ρ) a) = P.geom.ratMap (Sp.pt ρ) b

@[expose] def Match (y : κ → ZMod n) (x : ι → ZMod n) : Prop :=
  ∃ a u, Q.RepGeom y a u ∧ L.MatchRep a u x

variable {L} {y y' : κ → ZMod n} {x x' : ι → ZMod n} {a : Q.geom.ratPt} {u : Q.L}

section

omit [Fintype ι] [Fintype κ]

lemma Match.add (h : L.Match y x) (h' : L.Match y' x') :
    L.Match (y + y') (x + x') := by
  obtain ⟨a, u, ra, ma, b, rb, e⟩ := h
  obtain ⟨a', u', ra', ma', b', rb', e'⟩ := h'
  refine ⟨_, _, ra.add ra', ?_⟩
  rw [MatchRep, map_add, map_add]
  exact ⟨L.f.U.add_mem ma ma', _, rb.add rb', by rw [L.f.geo_add ma ma', e, e', map_add]⟩

variable [NeZero n]

lemma Match.cast (h : L.Match y x) {m : ℕ} (d : m ∣ n) :
    L.Match (ZMod.castHom d (ZMod m) ∘ y) (ZMod.castHom d (ZMod m) ∘ x) := by
  obtain ⟨a, u, ra, ma, b, rb, e⟩ := h
  refine ⟨_, _, ra.cast d, ?_⟩
  rw [MatchRep, map_nsmul]
  exact ⟨L.f.U.nsmul_mem ma _, _, rb.cast d, by rw [L.f.geo_nsmul _ ma, e, map_nsmul]⟩

lemma MatchRep.unique (h : L.MatchRep a u x) (h' : L.MatchRep a u x') : x = x' := by
  obtain ⟨-, b, rb, e⟩ := h
  obtain ⟨-, b', rb', e'⟩ := h'
  obtain rfl := P.local_injective ρ (e.symm.trans e')
  exact Rep.unique rb rb'

variable [PeakGeometry]

lemma MatchRep.shift (h : L.MatchRep a u x) (w : Q.L) :
    L.MatchRep (a + Q.jGeom w) (u + n • w) x := by
  obtain ⟨ma, b, rb, e⟩ := h
  rw [MatchRep, map_add, map_add, map_nsmul]
  have mw : Q.geom.ratMap (Sp.pt ρ) (Q.jGeom w) ∈ L.f.U := L.mem w
  refine ⟨L.f.U.add_mem ma mw, _, rb.shift _, ?_⟩
  rw [L.f.geo_add ma mw, e, map_add]
  exact congrArg (_ + ·) (L.compat w)

end

variable [NeZero n] [PeakGeometry]

theorem IsEtMod.grid {T : Matrix κ ι (ZMod n)} (h : L.IsEtMod T) (y : κ → ZMod n)
    (w : P.L) (hw : ∀ i, w i = L.lat (Q.tag y) i / n) :
    L.f.geo (Q.gridLocal ρ y) - P.jLocal ρ w = P.gridLocal ρ (Tᵀ *ᵥ y) := by
  obtain ⟨-, b, rb, e⟩ := h _ _ _ (Q.repGeom_grid y)
  rw [gridLocal, e, gridLocal, (rb.shift (-w)).grid, map_add, map_neg, map_neg]
  · exact sub_eq_add_neg _ (P.jLocal ρ w)
  · intro i
    let z := L.lat (Q.tag y)
    have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
    have : (L.lat (Q.tag y) + n • -w) i = z i % n := by
      rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.neg_apply, hw, Int.emod_def, mul_neg,
        sub_eq_add_neg]
    rw [this]
    exact ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩

omit [Fintype ι]

lemma Match.rep (h : L.Match y x) (ra : Q.RepGeom y a u) :
    L.MatchRep a u x := by
  obtain ⟨_, _, r, t⟩ := h
  obtain ⟨_, rfl, rfl⟩ := (r.eq_iff ra).mp rfl
  exact t.shift _

lemma Match.unique (h : L.Match y x) (h' : L.Match y x') : x = x' := by
  obtain ⟨_, _, ra, t⟩ := h
  exact t.unique (h'.rep ra)

lemma exists_match (g : L.ContainsGrid n) (y : κ → ZMod n) :
    ∃ x, L.Match y x := by
  let a := Q.gridGeom y
  let z := Q.geom.ratMap (Sp.pt ρ) a
  have r := Q.repGeom_grid y
  have m : z ∈ L.f.U := g y
  have e : n • z = Q.jLocal ρ (Q.tag y) := by
    dsimp [z, a]
    rw [← map_nsmul, r.equation]
    rfl
  have t : n • L.f.geo z = P.jLocal ρ (L.lat (Q.tag y)) := by
    rw [← L.f.geo_nsmul n m, e, L.compat]
  obtain ⟨x, b, rb, eb⟩ := exists_local_repGeom t
  exact ⟨x, _, _, r, m, b, rb, eb.symm⟩

theorem exists_match_linear (g : L.ContainsGrid n) :
    ∃ F : (κ → ZMod n) →ₗ[ZMod n] (ι → ZMod n), ∀ y, L.Match y (F y) := by
  choose f hf using exists_match g
  let F := AddMonoidHom.mk' f fun y y' => (hf _).unique ((hf y).add (hf y'))
  exact ⟨F.toZModLinearMap n, hf⟩

lemma isEtMod_iff {T : Matrix κ ι (ZMod n)} :
    L.IsEtMod T ↔ ∀ y, L.Match y (Tᵀ *ᵥ y) := by
  constructor
  · intro h y
    exact ⟨_, _, Q.repGeom_grid y, h _ _ _ (Q.repGeom_grid y)⟩
  · intro h y a u r
    exact (h y).rep r

theorem existsUnique_isEtMod (g : L.ContainsGrid n) :
    ∃! T : Matrix κ ι (ZMod n), L.IsEtMod T := by
  obtain ⟨F, hf⟩ := exists_match_linear g
  convert existsUnique_linear_matrix F using 1
  ext T
  rw [isEtMod_iff]
  refine forall_congr' fun y => ⟨fun h => h.unique (hf y), ?_⟩
  intro e
  rw [e]
  exact hf y

lemma IsEtMod.row {T : Matrix κ ι (ZMod n)} (h : L.IsEtMod T)
    [DecidableEq κ] (j : κ) :
    L.Match (Pi.single j (1 : ZMod n)) (T j) := by
  simpa [Matrix.row] using isEtMod_iff.mp h (Pi.single j 1)

theorem isEtMod_compat {m : ℕ} [NeZero m] {S : Matrix κ ι (ZMod m)}
    {T : Matrix κ ι (ZMod n)} (h : L.IsEtMod T) (h' : L.IsEtMod S)
    (d : m ∣ n) (j : κ) (i : ι) :
    ZMod.castHom d (ZMod m) (T j i) = S j i := by
  classical
  have a := (h.row j).cast d
  rw [show ZMod.castHom d (ZMod m) ∘ Pi.single j 1 = Pi.single j 1 by
      ext k; by_cases k = j <;> simp [*]] at a
  exact congrFun (a.unique (h'.row j)) i

omit [PeakGeometry] in
private lemma padic_lift (ℓ : Nat.Primes) (z : ∀ k : ℕ, ZMod (ℓ.1 ^ k))
    (h : ∀ i j (d : i ≤ j), ZMod.castHom (pow_dvd_pow ℓ.1 d) (ZMod (ℓ.1 ^ i)) (z j) = z i) :
    ∃ x : ℤ_[ℓ.1], ∀ k, PadicInt.toZModPow k x = z k := by
  let f (k : ℕ) := Polynomial.eval₂RingHom (Int.castRingHom _) (z k)
  have x (k) : f k Polynomial.X = z k := Polynomial.eval₂_X ..
  have c (i j) (d : i ≤ j) :
      (ZMod.castHom (pow_dvd_pow ℓ.1 d) (ZMod (ℓ.1 ^ i))).comp (f j) = f i := by
    ext1
    · exact Subsingleton.elim ..
    rw [RingHom.comp_apply, x, x]
    exact h i j d
  exact ⟨PadicInt.lift c Polynomial.X, fun k =>
    (RingHom.congr_fun (PadicInt.lift_spec c k) Polynomial.X).trans (x k)⟩

theorem existsUnique_et (ℓ : Nat.Primes) (g : Q.GridsInTube ρ L.model ℓ) :
    ∃! T, L.IsEt ℓ T := by
  choose T ht un using fun k => existsUnique_isEtMod (L := L) (n := ℓ.1 ^ k)
    (fun y => L.tube_mem _ (g _ y))
  choose a ha using fun j i => padic_lift ℓ (fun k => T k j i)
    (fun k k' d => isEtMod_compat (ht k') (ht k) _ _ _)
  let A := Matrix.of a
  refine ⟨A, fun k => ?_, fun B hb => ?_⟩
  · rw [show A.map (PadicInt.toZModPow k) = T k by ext j i; exact ha j i k]
    exact ht k
  · ext j i
    exact PadicInt.ext_of_toZModPow.mp (fun k =>
      (congrArg (fun M => M j i) (un k _ (hb k))).trans (ha j i k).symm)

end Link
end OAI.NumberTheory.Transcendence.Exponential.Peak

namespace OAI.NumberTheory.Transcendence.Exponential

theorem LinkFacts.assemblyStep [PeakGeometry] : LinkFacts :=
  fun _ _ _ _ _ _ _ _ _ _ _ L => ⟨L.existsUnique_dr, fun ℓ g => Peak.Link.existsUnique_et ℓ g⟩

end OAI.NumberTheory.Transcendence.Exponential
