module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Root
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Separable adjustment of the root coordinates

Direct square-zero lifting. Off the special locus, specifying the lift
of the adjusted coordinates prescribes (and is prescribed by) the lift
of the raw coordinates.
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

open Function Wall

section

variable {k : Type} [Field k] {A B : CommAlgCat.{0} k}

private def q {T : CommAlgCat.{0} k} (I : Ideal T) :
    T ⟶ CommAlgCat.of k (T ⧸ I) :=
  CommAlgCat.ofHom (Ideal.Quotient.mkₐ _ _)

private lemma formal (f : A ⟶ B) :
    f.hom.toRingHom.FormallyEtale ↔
      ∀ (T : CommAlgCat.{0} k) (I : Ideal T), I ^ 2 = ⊥ →
        ∀ (a : A ⟶ T) (b : B ⟶ CommAlgCat.of k (T ⧸ I)),
          f ≫ b = a ≫ q I → ∃! g, g ≫ q I = b ∧ f ≫ g = a := by
  let := f.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq (fun x => (f.hom.commutes x).symm)
  change Algebra.FormallyEtale A B ↔ _
  rw [Algebra.FormallyEtale.iff_comp_bijective]
  constructor
  · intro h T I hI a b sq
    let := a.hom.toRingHom.toAlgebra
    have : IsScalarTower k A T := .of_algebraMap_eq (fun x => (a.hom.commutes x).symm)
    let b' : B →ₐ[A] T ⧸ I :=
      { b.hom.toRingHom with commutes' := fun x => congrArg (·.hom x) sq }
    obtain ⟨g, hg⟩ := (h I hI).surjective b'
    refine ⟨CommAlgCat.ofHom (g.restrictScalars k),
      ⟨CommAlgCat.hom_ext (AlgHom.ext fun x => ?_),
       CommAlgCat.hom_ext (AlgHom.ext fun x => g.commutes x)⟩, ?_⟩
    · have := DFunLike.congr_fun hg x
      exact this
    · rintro l ⟨hl, e⟩
      let l' : B →ₐ[A] T :=
        { l.hom.toRingHom with commutes' := fun x => congrArg (·.hom x) e }
      have : l' = g := (h I hI).injective
        ((AlgHom.ext (fun x => congrArg (·.hom x) hl)).trans hg.symm)
      exact congrArg (fun l => CommAlgCat.ofHom (l.restrictScalars k)) this
  · intro h T _ _ I hI
    rw [bijective_iff_existsUnique]
    intro b
    let := ((algebraMap A T).comp (algebraMap k A)).toAlgebra
    have : IsScalarTower k A T := .of_algebraMap_eq fun _ => rfl
    obtain ⟨g, ⟨hg,e⟩, he⟩ := h (.of k T) I hI
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A T))
      (CommAlgCat.ofHom (b.restrictScalars k))
      (CommAlgCat.hom_ext (AlgHom.ext fun x => b.commutes x))
    refine ⟨{ g.hom.toRingHom with commutes' := fun x => congrArg (·.hom x) e },
      AlgHom.ext (fun x => congrArg (·.hom x) hg), fun l hl => ?_⟩
    have := he (CommAlgCat.ofHom (l.restrictScalars k))
      ⟨congrArg (fun g => CommAlgCat.ofHom (g.restrictScalars k)) hl,
        CommAlgCat.hom_ext (AlgHom.ext fun x => l.commutes x)⟩
    exact AlgHom.ext (fun x => congrArg (·.hom x) this)

private lemma constraint {σ ρ : Type} (s : B) (u : σ → B) (v : ρ → B)
    (f : B ⟶ A) (a : P k (I σ ρ) ⟶ A) :
    poly (join s u v) ≫ f = a ↔ f.hom s = a.hom (var none) ∧
      (∀ i, f.hom (u i) = a.hom (var (some (.inl i)))) ∧
      ∀ i, f.hom (v i) = a.hom (var (some (.inr i))) := by
  have e i : (poly (join s u v) ≫ f).hom (var i) = f.hom (join s u v i) :=
    congrArg f.hom (poly_var _ _)
  constructor
  · rintro rfl
    exact ⟨(e none).symm, fun i => (e (some (.inl i))).symm,
      fun i => (e (some (.inr i))).symm⟩
  · rintro ⟨h, h', h''⟩
    refine poly_ext (fun i => (e i).trans ?_)
    rcases i with _ | (i|i)
    · exact h
    · exact h' _
    · exact h'' _

private lemma stable (p : ℕ) [Fact p.Prime] [CharP k p]
    {J : Ideal A} (h : J ^ 2 = ⊥) {x y : A} (e : (q J).hom x = (q J).hom y) :
    x ^ p = y ^ p := by
  have hx : x - y ∈ J := Ideal.Quotient.eq.mp e
  have le : J ^ p ≤ ⊥ :=
    (Ideal.pow_le_pow_right (Fact.out : p.Prime).two_le).trans h.le
  rw [← pfrob_apply, ← pfrob_apply, ← sub_eq_zero, ← map_sub]
  exact le (Ideal.pow_mem_pow hx p)

private lemma adjust {σ ρ : Type} (s : B) (u : σ → B) (v : ρ → B)
    (h : (poly (join s u v)).hom.toRingHom.FormallyEtale) (hs : IsUnit s)
    (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ) (w : ρ → B) :
    (poly (join s u (fun i => w i ^ p + s ^ n * v i))).hom.toRingHom.FormallyEtale := by
  rw [formal] at *
  intro T J hJ a b e
  obtain ⟨bs, bu, bv⟩ := (constraint ..).mp e
  let t := a.hom (var none)
  let u' (i : σ) := a.hom (var (some (.inl i)))
  let z (i : ρ) := a.hom (var (some (.inr i)))
  change b.hom s = (q J).hom t at bs
  have unit : IsUnit t := ((show IsNilpotent J from ⟨2, hJ⟩).isUnit_quotient_mk_iff).mp
    (show IsUnit ((q J).hom t) by rw [← bs]; exact hs.map _)
  choose c hc using fun i => (show Surjective (q J).hom from
    Ideal.Quotient.mk_surjective) (b.hom (w i))
  choose r hr using fun i => (unit.pow n).dvd (a := z i - c i ^ p)
  have hr' i : z i = c i ^ p + t ^ n * r i := by rw [← hr, add_sub_cancel]
  have br i : b.hom (v i) = (q J).hom (r i) := by
    have g : b.hom _ = (q J).hom (z i) := bv i
    rw [hr', map_add, map_pow, map_mul, map_pow, bs, map_add, map_pow, hc, map_mul,
      map_pow] at g
    exact (((unit.map _).pow n).mul_right_inj).mp (add_left_cancel g)
  let a' := poly (join t u' r)
  have e' : poly (join s u v) ≫ b = a' ≫ q J := by
    refine poly_ext fun i => ?_
    change b.hom ((poly _).hom _) = (q J).hom ((poly _).hom _)
    rw [poly_var, poly_var]
    rcases i with _ | (i|i)
    · exact bs
    · exact bu i
    · exact br i
  have ex := h _ _ hJ a' b e'
  refine (existsUnique_congr fun g => and_congr_right fun hg => ?_).mp ex
  rw [constraint, constraint, poly_var]
  refine and_congr_right fun hs => ?_
  refine and_congr (forall_congr' fun i => by rw [poly_var]; rfl) (forall_congr' fun i => ?_)
  rw [poly_var]
  have e : g.hom (w i) ^ p = c i ^ p :=
    stable p hJ ((congrArg (·.hom (w i)) hg).trans (hc i).symm)
  change g.hom s = t at hs
  change g.hom (v i) = r i ↔ g.hom _ = z i
  rw [map_add, map_pow, map_mul, map_pow, hs, e, hr', add_right_inj, (unit.pow n).mul_right_inj]

public lemma fg_map (a : A ⟶ B) (fg : Algebra.FiniteType k B) :
    a.hom.toRingHom.FiniteType := by
  let := a.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq (fun x => (a.hom.commutes x).symm)
  exact Algebra.FiniteType.of_restrictScalars_finiteType k A B

end

variable {G : Ground} {σ ρ : Type} [Finite σ] [Finite ρ] {D : Raw G σ ρ}
variable {M : Root D} {H : Geometry D}

public lemma Root.FieldView.adjusted_etale (W : M.FieldView H) :
    (M.adjusted ≫ toAway M.s).hom.toRingHom.Etale := by
  let l := toAway M.s
  have ft := (openImm_toAway M.s).etale.smooth.locallyFinitePresentation.locallyFiniteType.spec
  have fg : (M.adjusted ≫ l).hom.toRingHom.FiniteType := ft.comp (fg_map M.adjusted M.fg)
  have : IsNoetherianRing (P G.k (I σ ρ)) :=
    inferInstanceAs (IsNoetherianRing (MvPolynomial ..))
  let := (M.adjusted ≫ l).hom.toRingHom.toAlgebra
  refine ⟨?_, Algebra.FinitePresentation.of_finiteType.mp fg⟩
  let s := l.hom M.s
  let u := l.hom ∘ M.u
  let v := l.hom ∘ M.v
  let w := l.hom ∘ M.pre
  have raw : M.raw ≫ l = poly (join s u v) := by
    refine poly_ext (fun i => ?_)
    rw [poly_var]
    rcases i with _ | (i|i) <;> rfl
  have adj : M.adjusted ≫ l = poly (join s u (fun i => w i ^ G.p + s ^ M.q * v i)) := by
    refine poly_ext (fun i => ?_)
    rw [poly_var]
    change l.hom ((poly _).hom _) = _
    rw [poly_var]
    rcases i with _ | (i|i)
    · rfl
    · rfl
    · change l.hom (_ + _ * _) = _
      rw [map_add, map_pow, map_mul, map_pow]
      rfl
  change (M.adjusted ≫ l).hom.toRingHom.FormallyEtale
  rw [adj]
  exact adjust s u v (by rw [← raw]; exact W.etale.spec.1)
    (isUnit_toAway M.s) G.p M.q w

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
