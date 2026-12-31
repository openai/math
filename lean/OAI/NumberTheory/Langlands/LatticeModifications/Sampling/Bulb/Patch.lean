module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.MeadowRoot
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Spread
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Extending an open deperfection to a boundary

Patch a finite-type algebra at the boundary, retaining some
finite elements and recovering the algebra off the boundary.
Apply this to build the root coordinate chart.
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

open Function

section
variable {k : Type} [Field k] {R F : CommAlgCat.{0} k}

private lemma patch {s t : R} {n : ℕ} (ht : s ^ n = t)
    (dense : Injective (toAway t).hom)
    (j : F ⟶ AwayAlg t) (inj : Injective j.hom)
    (u : F) (unit : IsUnit u) (eqn : j.hom u = (toAway t).hom s)
    (fg : Algebra.FiniteType k F)
    (v : Set R) (hv : v.Finite)
    (hit : ∀ r ∈ v, (toAway t).hom r ∈ j.hom.range) :
    ∃ (B : CommAlgCat.{0} k) (b : B ⟶ R) (w : B) (f : AwayAlg w ⟶ F),
      Algebra.FiniteType k B ∧ Injective b.hom ∧ b.hom w = s ∧
      toAway w ≫ f ≫ j = b ≫ toAway t ∧ v ⊆ b.hom.range ∧ IsIso f := by
  obtain ⟨l, hl⟩ := fg.out
  choose m r h using fun i : l => IsLocalization.Away.surj t (j.hom i)
  let V := insert s (v ∪ Set.range r)
  have vv : V.Finite := (hv.union (Set.finite_range _)).insert _
  let B := Algebra.adjoin k V
  have le : B ≤ j.hom.range.comap (toAway t).hom := by
    apply Algebra.adjoin_le
    rintro x (rfl|xv|⟨i, rfl⟩)
    · exact ⟨_, eqn⟩
    · exact hit x xv
    · exact ⟨i.val * (u ^ n) ^ m i, by
        change j.hom _ = _
        rw [map_mul, map_pow, map_pow, eqn, ← map_pow _ s n, ht]
        exact h i⟩
  let B' := CommAlgCat.of k B
  let b : B' ⟶ R := CommAlgCat.ofHom B.val
  let w : B' := ⟨s, Algebra.subset_adjoin (Set.mem_insert ..)⟩
  let g : B' ⟶ F := CommAlgCat.ofHom ((AlgEquiv.ofInjective j.hom inj).symm.toAlgHom.comp
    (((toAway t).hom.comp B.val).codRestrict _ (fun x => le x.property)))
  have e : g ≫ j = b ≫ toAway t :=
    CommAlgCat.hom_ext (AlgHom.ext fun x => congrArg Subtype.val
      ((AlgEquiv.ofInjective j.hom inj).apply_symm_apply ⟨_, le x.property⟩))
  have eq (x : B') : j.hom (g.hom x) = (toAway t).hom (b.hom x) :=
    congrArg (·.hom x) e
  have gu : g.hom w = u := inj ((eq w).trans eqn.symm)
  obtain ⟨f, ef⟩ := exists_liftAway w g (gu.symm ▸ unit)
  refine ⟨B', b, w, f, .adjoin_of_finite vv, Subtype.val_injective, rfl,
    by rw [← Category.assoc, ef, e], fun x hx =>
    ⟨⟨_, Algebra.subset_adjoin (Or.inr (Or.inl hx))⟩, rfl⟩, ?_⟩
  have comm (x : B') : j.hom (f.hom ((toAway w).hom x)) = (toAway t).hom x.val :=
    congrArg (·.hom x) (show (toAway w ≫ f) ≫ j = b ≫ toAway t by rwa [ef])
  suffices h : Bijective f.hom from (CommAlgCat.isoMk (AlgEquiv.ofBijective f.hom h)).isIso_hom
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y zero
    obtain ⟨m, x, e⟩ := IsLocalization.Away.surj w y
    change y * (toAway w).hom w ^ m = (toAway w).hom x at e
    have x0 : x = 0 := Subtype.ext (dense (by
      change _ = (toAway t).hom 0
      rw [← comm, ← e, map_mul, zero, zero_mul, map_zero, map_zero]))
    rw [x0, map_zero] at e
    exact ((isUnit_toAway w).pow m).mul_left_eq_zero.mp e
  · suffices h : ⊤ ≤ f.hom.range from fun _ => h trivial
    rw [← hl]
    apply Algebra.adjoin_le
    rintro x hx
    let i : l := ⟨x, hx⟩
    let z : B' := ⟨r i, Algebra.subset_adjoin (Or.inr (Or.inr ⟨_, rfl⟩))⟩
    have un := ((isUnit_toAway w).pow n).pow (m i)
    obtain ⟨y, hy⟩ := un.dvd (a := (toAway w).hom z)
    refine ⟨y, inj ((isUnit_toAway t).pow (m i) |>.mul_left_cancel ?_)⟩
    rw [mul_comm _ (j.hom x)]
    refine Eq.trans ?_ (h i).symm
    change _ = (toAway t).hom z.val
    change (toAway w).hom z = ((toAway w).hom w ^ _) ^ _ * y at hy
    rw [← comm, hy, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, comm w,
      ← map_pow _ w.val]
    rw [show w.val ^ n = t from ht]
    rfl

end

open Wall

variable {G : Ground} {σ ρ : Type} [Finite σ] [Finite ρ] {D : Raw G σ ρ}

private lemma pack {F : G.Alg} (e : ℕ)
    (w : I σ ρ → D.R) (x : ρ → D.R)
    (pow : ∀ i, w i ^ G.p ^ e = join D.t D.w D.z i)
    (pow' : ∀ i, x i ^ G.p = D.S i)
    (dense : Injective (toAway D.t).hom)
    (v : Set D.R) (hv : v.Finite)
    (gen : ∀ y : D.R, ∃ n : ℕ, y ^ G.p ^ n ∈ Algebra.adjoin G.k v)
    (δ : P G.k (I σ ρ) ⟶ F)
    (j : F ⟶ AwayAlg D.t)
    (fg : Algebra.FiniteType G.k F) (inj : Injective j.hom)
    (unit : IsUnit (δ.hom (var none)))
    (eqn : ∀ i, j.hom (δ.hom (var i)) = (toAway D.t).hom (w i))
    (hit : ∀ r ∈ v ∪ Set.range x, (toAway D.t).hom r ∈ j.hom.range) :
    ∃ (M : Root D) (f : AwayAlg M.s ⟶ F),
      IsIso f ∧ M.e = e ∧ (M.raw ≫ toAway M.s) ≫ f = δ ∧
      toAway M.s ≫ f ≫ j = M.send ≫ toAway D.t := by
  obtain ⟨B, b, s, f, fb, ib, bs, sq, vv, iso⟩ := patch
    (show w none ^ G.p ^ e = D.t from pow _) dense j inj _ unit (eqn none) fg
    _ ((hv.union (Set.finite_range x)).union (Set.finite_range w)) (by
      rintro r (hr|⟨i, rfl⟩)
      · exact hit r hr
      exact ⟨_, eqn i⟩)
  have le : Algebra.adjoin G.k v ≤ b.hom.range :=
    Algebra.adjoin_le (fun _ h => vv (Or.inl (Or.inl h)))
  choose u hu using fun i => vv (Or.inr (Set.mem_range_self i))
  choose z hz using fun i => vv (Or.inl (Or.inr (Set.mem_range_self i)))
  have w' (i) : b.hom ((poly u).hom (var i)) = w i := (poly_var u i).symm ▸ hu i
  let M : Root D := {
    B := B
    e := e
    raw := poly u
    pre := z
    send := b
    fg := fb
    rooted := ⟨ib, fun y => (gen y).imp (fun _ h => le h)⟩
    reaches i := by rw [map_pow, show b.hom (z i) = _ from hz i, pow']
    power i := by rw [w', pow] }
  have m : s = (poly u).hom (var none) := ib (bs.trans (w' _).symm)
  subst s
  exact ⟨M, f, iso, rfl, poly_ext (fun i =>
    inj ((congrArg (·.hom ((poly u).hom (var i))) sq).trans (by
      change (toAway D.t).hom (b.hom _) = _
      rw [w']; exact (eqn i).symm))), sq⟩

public lemma root_algebra [ChartedAPI G.k] [FiniteRoot G.k] (D : Raw G σ ρ)
    (hp : PerfectQP (Spec D.R)) (dense : Injective (toAway D.t).hom)
    {L : G.Alg} [PerfectRing L G.p] (a : P G.k (I σ ρ) ⟶ L)
    (c : L ⟶ AwayAlg D.t) (ha : PerfectEquiv G.p (Spec.map a))
    (hc : Etale (Spec.map c))
    (eqn : a ≫ c = poly (join D.t D.w D.z) ≫ toAway D.t) :
    ∃ (M : Root D) (b : P G.k (I σ ρ) ⟶ L) (l : AwayAlg M.s ⟶ AwayAlg D.t),
      poly (fun i => var i ^ M.q) ≫ b = a ∧
      Etale (Spec.map (M.raw ≫ toAway M.s)) ∧
      IsPushout b (M.raw ≫ toAway M.s) c l ∧
      toAway M.s ≫ l = M.send ≫ toAway D.t := by
  have rp := (isPerfect_spec ..).mp (hp.charted.isPerfect G.p)
  have : PerfectRing (AwayAlg D.t) G.p := perfectRing_away G.p D.t
  obtain ⟨v, hv, gen⟩ := FiniteRoot.generators G.p hp.charted
  choose x hx using fun i => (PerfectRing.bijective_frobenius (p := G.p)).surjective (D.S i)
  obtain ⟨ti, ti_eq⟩ : ∃ ti, (toAway D.t).hom D.t * ti = 1 :=
    isUnit_iff_exists_inv.mp (isUnit_toAway _)
  obtain ⟨t, ht, step⟩ := spread hc.spec (((hv.union (Set.finite_range x)).image
    (toAway D.t).hom).insert ti)
  obtain ⟨e, b, hpow, ib, cap⟩ := fit G.p ha ht
  choose w hw using (fun i => (pow_bij D.R G.p e).surjective (join D.t D.w D.z i))
  obtain ⟨F, δ, j, sq, et, inj, hit⟩ := step b ib cap
  dsimp only at hw
  have w' (i) : j.hom (δ.hom (var i)) = (toAway D.t).hom (w i) := by
    apply (pow_bij (AwayAlg D.t) G.p e).injective
    dsimp only
    rw [← map_pow, ← map_pow, ← map_pow, hw]
    simp only [← hpow, Category.assoc, sq.w] at eqn
    have := congrArg (·.hom (var i)) eqn
    change j.hom (δ.hom ((poly _).hom _)) = (toAway D.t).hom ((poly _).hom _) at this
    rwa [poly_var, poly_var] at this
  have unit : IsUnit (δ.hom (var none)) := by
    obtain ⟨y, hy⟩ := hit (Set.mem_insert ..)
    have eqq : δ.hom (var none) ^ G.p ^ e * y = 1 := by
      apply inj
      rw [map_mul, map_pow, w', ← map_pow, hw, map_one, show j.hom y = ti from hy]
      exact ti_eq
    exact (isUnit_pow_iff (pow_pos (Fact.out : G.p.Prime).pos e).ne').mp
      (isUnit_iff_exists_inv.mpr ⟨_, eqq⟩)
  have base_fg : (fromBase (P G.k (I σ ρ))).hom.toRingHom.FiniteType :=
    RingHom.finiteType_algebraMap.mpr (inferInstanceAs (Algebra.FiniteType G.k
      (MvPolynomial (I σ ρ) G.k)))
  have het : Etale (Spec.map δ) := locally_spec.mpr et
  have ft : δ.hom.toRingHom.FiniteType :=
    het.smooth.locallyFinitePresentation.locallyFiniteType.spec
  have fg : (fromBase F).hom.toRingHom.FiniteType := by
    rw [← fromBase_comp δ]
    exact ft.comp base_fg
  obtain ⟨M, f, iso, me, md, eq⟩ := pack e w x hw hx dense v hv gen δ j
    (RingHom.finiteType_algebraMap.mp fg) inj unit w'
    (fun r hr => hit (Or.inr ⟨_, hr, rfl⟩))
  refine ⟨M, b, f ≫ j, by rwa [Root.q, me], ?_,
    sq.of_iso' (.refl _) (.refl _) (asIso f) (.refl _) rfl md.symm rfl rfl, eq⟩
  have : IsIso (Spec.map (inv f)) :=
    ⟨Spec.map f, by rw [← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id],
      by rw [← Spec.map_comp, IsIso.inv_hom_id, Spec.map_id]⟩
  rw [show M.raw ≫ toAway M.s = δ ≫ inv f by rw [← md]; simp, Spec.map_comp]
  exact (OpenImm.of_isIso _).etale.comp het

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
