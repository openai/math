module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.LocalSpecialization
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.AffineVanishing
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.Scheme
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes.SmoothLifting
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Deep.Artin.EBOps
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.AffinePresentations
public import OAI.NumberTheory.Transcendence.Deep.Et.Continuity

/-!
# Surging out to neighborhoods

* Refinement via rigidity.
* Coarse uniform bound on tube dimension in étale cohomology, via
  continuity and Artin comparison followed by Betti affine vanishing.
* Affine vanishing for étale cohomology in positive characteristic:
  lift to characteristic zero smoothly, and use the same strategy
  (here with clean dimension control, and with rigidity).

All three use the tower approximating an affine henselization.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits
namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes
open Et Spread EtaleRealization

variable {X Y Z : Scheme.{0}} {p n : ℕ} {i : ℤ}

/-! ## Refinement by continuity -/
section
variable [EtCoherence] [SiteTower.Continuity.{1, 1, 0, 0, 0}]

lemma refined [Rigidity] [IsAffine X] {f : Y ⟶ X} (hf : IsSpecial p f)
    (hn : 0 < n) (x : cohom (ZMod n) X i) (hx : pullH _ f i x = 0) :
    ∃ W, ∃ j : W ⟶ X, IsAffine W ∧ IsNeighborhood p j ∧ pullH _ j i x = 0 := by
  have h : pullH _ (Hen.π p X) i x = 0 := by
    apply (Rigidity.special hf hn i).injective
    change pullH _ hf.lift i _ = pullH _ hf.lift i _
    rw [map_zero, ← LinearMap.comp_apply, ← pullH_comp, hf.lift_π, hx]
  let S := system p X
  let a : Stage S.I := Classical.ofNonempty
  let y := pullH _ (S.proj a) i x
  have eq {b} (e : a.val ≤ b) :
      pullH _ (S.tower.map e) i y = pullH _ (S.proj b) i x := by
    rw [← S.compat e, pullH_comp, LinearMap.comp_apply]
  obtain ⟨b, e, hy⟩ := (isHColim S.tower (ZMod n) i).eq (i := a) (x := y) (y := 0)
    ((eq le_top).trans (h.trans (map_zero _).symm))
  refine ⟨_, _, S.affine b, S.nhd b.property, ?_⟩
  exact (eq e).symm.trans (hy.trans (map_zero _))

public theorem _root_.OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Refinement.assemblyStep
    [Rigidity] : Refinement where
  kill {R k σ} _ _ _ {p} _ {_} hj {w} hw _ U {n} hn {i} x hx := by
    have hs : IsSpecial p (Sp.map w) :=
      IsSpecial.of_sp _ hw (hj.residue_zero w) (fun a ha =>
        (hj.radical a (fun h => (h.map w).ne_zero ha)).imp (fun _ => Ideal.mem_span_singleton.mpr))
    obtain ⟨W, g, hW, hg, hx'⟩ :=
      refined (hs.pullback (U.obj.cart _).pb.flip) (Nat.pos_of_ne_zero (nz hn).out) x hx
    have := hg.etale
    have : IsSFT g := {}
    let T : SchFT R := ⟨W, g ≫ U.obj.π⟩
    have : IsAffine T.X := hW
    have : LocallyOfFinitePresentation T.π := inferInstanceAs (LocallyOfFinitePresentation (g ≫ U.obj.π))
    obtain ⟨V, ⟨e⟩⟩ := EffectivePlaces.exists_ap T
    refine ⟨V, e.inv ≫ ⟨g, rfl⟩, (IsNeighborhood.of_isIso p e.inv.hom).comp hg, ?_⟩
    change pullH _ (e.inv.hom ≫ g) i x = 0
    rw [pullH_comp, LinearMap.comp_apply, hx', map_zero]

end

/-! ## Bounding cohomology by dimension -/

variable {k : Type} [Field k] [IsAlgClosed k]

section
variable [ArtinComparison] [ZigComparison] [BettiVanishing]

lemma bound (σ : k →+* ℂ)
    [IsAffine Z] (f : Z ⟶ Sp k) [Smooth f] (hz : ∀ z, (f.rdim z : ℤ) < i)
    (n : ℕ) [NeZero n] :
    Subsingleton (cohom (ZMod n) Z i) := by
  have : IsSFT f := {}
  let T : SchFT k := ⟨Z, f⟩
  have : Smooth T.π := ‹Smooth f›
  have : IsAffine T.X := ‹IsAffine Z›
  exact ⟨fun _ _ => (Arch.bijective_EB T (Sp.pt σ) n i).injective
    ((BettiVanishing.van σ T i hz (ZMod n)).elim ..)⟩

variable [EtCoherence] [SiteTower.Continuity.{1, 1, 0, 0, 0}]

lemma hen_bound (σ : k →+* ℂ)
    [IsAffine X] [IsAffine Z] (f : Z ⟶ Sp k) [Smooth f] (hz : ∀ z, (f.rdim z : ℤ) < i)
    {g : Z ⟶ X} {a : Y ⟶ Hen p X} {b : Y ⟶ Z}
    (sq : IsPullback a b (Hen.π p X) g) (n : ℕ) [NeZero n] :
    Subsingleton (cohom (ZMod n) Y i) := by
  let S := system p X
  have nat : S.tower.Natural (Tower.const _ X) S.proj :=
    fun _ _ e => (S.compat e).trans (Category.comp_id _).symm
  let cart := Tower.cartesian_const (I := S.I) g
  let U := Tower.pb nat cart.natural
  have : U.Good := (cart.pb_fst nat).good_of_qcqs (fun j =>
    inferInstanceAs (QuasiCompact (pullback.fst (S.proj j) g)))
    (fun j => inferInstanceAs (QuasiSeparated (pullback.fst (S.proj j) g)))
  have van (j : Stage S.I) : Subsingleton (cohom (ZMod n) (U.obj j) i) := by
    have := (S.nhd j.property).etale
    have := S.affine j
    let t := pullback.snd (S.proj j) g
    exact bound σ (t ≫ f) (fun y => by rw [t.rdim_comp, t.rdim_of_etale, zero_add]; exact hz _) _
  let e : Y ≅ U.obj ⊤ := sq.isoPullback
  refine subsingleton_of_forall_eq 0 (fun x => ?_)
  have eq : pullH _ e.inv i x = 0 := by
    obtain ⟨j, y, hy⟩ := (isHColim U (ZMod n) i).surj (pullH _ e.inv i x)
    rw [← hy, (van j).elim y 0, map_zero]
  have h := congrArg (pullH (ZMod n) e.hom i) eq
  rw [map_zero, ← LinearMap.comp_apply, ← pullH_comp, e.hom_inv_id, pullH_id] at h
  exact h

end

/-! ## Coarse bound -/

lemma generic_model (s : ValuationBase) (D : PolynomialModel s.O s.p) :
    ∃ U, IsAffine U ∧ ∃ (j : U ⟶ model.obj D),
      IsGeneric s.p j ∧ Smooth (j ≫ modelOver D) := by
  let A := PolynomialModel.Loc s.p D.A
  let j : Sp A ⟶ model.obj D := Sp.map (algebraMap D.A A)
  refine ⟨_, inferInstance, j, high_map_loc _, ?_⟩
  have e : j ≫ modelOver D = Sp.map (algebraMap s.O A) := by
    rw [IsScalarTower.algebraMap_eq s.O D.A A, Sp.map_comp]
    rfl
  rw [e]
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr D.smooth)

public theorem TubeBound.assemblyStep
    [EtCoherence] [SiteTower.Continuity.{1, 1, 0, 0, 0}]
    [ArtinComparison] [ZigComparison] [BettiVanishing] :
    TubeBound where
  relative s σ D {Y T} _ {g} _ {l r} sq := by
    obtain ⟨U, hU, j, hj, sm⟩ := generic_model s D
    let f := (generic s).lift (j ≫ modelOver D) hj.mem
    have e : f ≫ s.gen = _ := (generic s).lift_comp _ _
    have : Smooth f :=
      MorphismProperty.of_isPullback (P := @Smooth)
        ((generic s).isPullback (b := 𝟙 U)
          ⟨hj.mem, fun _ _ _ => Scheme.Hom.pt_bijective _⟩
          (e.trans (Category.id_comp _).symm)).flip sm
    let k := hj.lift (tubeMap.app D) (high_tube D)
    have w : k ≫ j = _ := hj.lift_comp _ _
    have u : k ≫ f = tubeOver s D := by
      rw [← cancel_mono s.gen, Category.assoc, e, ← Category.assoc, w, tubeOver_gen]
    let v := pullback.lift (l ≫ k) r (show (l ≫ k) ≫ f = r ≫ g by
      rw [Category.assoc, u, sq.w])
    have pb : IsPullback l v k (pullback.fst f g) := by
      refine .of_bot ?_ (pullback.lift_fst ..).symm (.of_hasPullback f g)
      unfold v
      rw [pullback.lift_snd, u]
      exact sq
    have pb' : IsPullback (tubeIncl.app D) k (Hen.π s.p (model.obj D)) j :=
      (hj.isPullback ((high s.p).region _) w).flip
    let t := pullback.fst f g ≫ f
    obtain ⟨b, hb⟩ := (isCompact_range (Scheme.Hom.isLocallyConstant_rdim t).continuous).bddAbove
    refine ⟨b, fun i hi n hn => ?_⟩
    have : NeZero n := ⟨hn⟩
    exact hen_bound σ t (fun z => (Int.ofNat_le.mpr (hb ⟨z, rfl⟩)).trans_lt hi)
      (pb.paste_horiz pb') n

/-! ## Lifting for affine vanishing -/

open AlgebraicGeometry.Scheme.Hom

/-- Dimension-controlled version. -/
public theorem lift_dim {R A : Type} [CommRing R] [CommRing A]
    (a : R →+* A) (ha : Function.Surjective a)
    [IsAffine X] (f : X ⟶ Sp A) (d : ℕ) [SmoothOfRelativeDimension d f] :
    ∃ U, IsAffine U ∧ ∃ g : U ⟶ Sp R, ∃ j,
      SmoothOfRelativeDimension d g ∧ IsPullback f j (Sp.map a) g := by
  obtain ⟨hf, hx⟩ := smoothOfRelativeDimension_iff_rdim.mp ‹SmoothOfRelativeDimension d f›
  obtain ⟨Y, g, j, hY, hg, sq⟩ := Lift.affine a ha f
  have hc := g.isLocallyConstant_rdim.continuous
  let U : Y.Opens := ⟨g.rdim ⁻¹' {d}, (isOpen_discrete _).preimage hc⟩
  have : IsClosedImmersion U.ι := .of_isPreimmersion _ (by
    rw [U.range_ι]
    exact isClosed_singleton.preimage hc)
  have hj : Set.range j ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨x, rfl⟩
    exact (rdim_baseChange sq.flip x).symm.trans (hx x)
  let b := IsOpenImmersion.lift U.ι j hj
  have fac : b ≫ U.ι = j := IsOpenImmersion.lift_fac ..
  refine ⟨_, isAffine_of_isAffineHom U.ι, U.ι ≫ g, b,
    smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, fun x => ?_⟩, ?_⟩
  · rw [rdim_comp, rdim_of_etale, zero_add]
    exact x.property
  · rw [← fac] at sq
    refine IsPullback.of_pt (by rw [← Category.assoc, sq.w]) ?_ ?_
    · intro _ _ x y h h'
      exact sq.pt_ext h (by rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp, h'])
    · intro _ _ x y h
      rw [Scheme.pt.pt_comp] at h
      exact ⟨_, sq.ptLift_fst _ _ h, U.ι.pt_injective (by rw [← Scheme.pt.pt_comp]; exact sq.ptLift_snd _ _ h)⟩

omit [IsAlgClosed k] in
lemma special_equiv (s : ValuationBase) (e : s.σ ≃+* k) :
    IsSpecial s.p (Sp.map (e.toRingHom.comp s.i)) := by
  refine IsSpecial.of_sp _ (e.surjective.comp s.i_surj) ?_ ?_
  · rw [← map_natCast e, CharP.cast_eq_zero, map_zero]
  · intro x h
    have : s.i x = 0 := e.injective ((RingHom.mem_ker.mp h).trans (map_zero e).symm)
    exact (s.nilstep _ this).imp fun _ => Ideal.mem_span_singleton.mpr

omit [IsAlgClosed k] in
lemma van_slot [Rigidity] [EtCoherence] [SiteTower.Continuity.{1, 1, 0, 0, 0}]
    [ArtinComparison] [ZigComparison] [BettiVanishing]
    (s : ValuationBase) (σ : s.η →+* ℂ) (e : s.σ ≃+* k)
    [IsAffine X] (f : X ⟶ Sp k) (d : ℕ) [SmoothOfRelativeDimension d f]
    (hn : ¬ s.p ∣ n) (hi : (d : ℤ) < i) :
    Subsingleton (cohom (ZMod n) X i) := by
  obtain ⟨Y, hY, g, j, hg, sq⟩ := lift_dim (e.toRingHom.comp s.i) (e.surjective.comp s.i_surj) f d
  obtain ⟨sm, rd⟩ := smoothOfRelativeDimension_iff_rdim.mp hg
  let z := high s.p
  let w := (generic s).lift (z.incl Y ≫ g) (z.mem Y)
  have sq' : IsPullback w (z.incl Y) s.gen g :=
    (generic s).isPullback (z.region Y) ((generic s).lift_comp ..)
  have : Smooth w := MorphismProperty.of_isPullback (P := @Smooth) sq'.flip sm
  have := nz hn
  have van := hen_bound σ w (i := i) (fun x => by rw [rdim_baseChange sq'.flip, rd]; exact hi)
    (z.sq (Hen.π s.p Y)).flip n
  have : Subsingleton (cohom (ZMod n) (Hen s.p Y) i) :=
    ⟨fun _ _ => (high_pull s g hn i).injective (van.elim ..)⟩
  have sp := (special_equiv s e).pullback sq
  exact (Rigidity.special sp (NeZero.pos n) i).surjective.subsingleton

open Arith Arith.Local

omit [IsAlgClosed k] in
public theorem ff_prime (hk : FF k) : (ringChar k).Prime := by
  obtain ⟨n, hn, h⟩ := hk 2
  have lt : 2 < (2 : ℕ)^n := by simpa using Nat.pow_lt_pow_right (show 1 < 2 by decide) hn
  refine (CharP.char_is_prime_or_zero k _).resolve_right (fun e => ?_)
  have hd : ringChar k ∣ 2^n-2 := by rw [← ringChar.spec, Nat.cast_sub lt.le]; simp [h]
  rw [e, zero_dvd_iff] at hd
  omega

public theorem ff_res (p : ℕ) [Fact p.Prime] : FF (res (Qpbar p)) := by
  intro x
  by_cases h : x = 0
  · exact ⟨2, by decide, by simp [h]⟩
  obtain ⟨n, hn, hx⟩ := exists_pow_eq_one_res p h
  have := nz hn
  exact ⟨n+1, Nat.add_lt_add_right (NeZero.pos n) 1, by rw [pow_succ, hx, one_mul]⟩

public theorem ff_closure (hk : FF k) (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k] :
    IsAlgClosure (ZMod p) k := by
  refine ⟨inferInstance, ⟨fun x => ?_⟩⟩
  obtain ⟨n, hn, h⟩ := hk x
  refine ⟨Polynomial.X^n - Polynomial.X, sub_ne_zero.mpr (fun e => ?_), by simp [h]⟩
  exact hn.ne' (by simpa using congrArg Polynomial.natDegree e)

public theorem ff_equiv (hk : FF k) (p : ℕ) [Fact p.Prime] [CharP k p] :
    Nonempty (res (Qpbar p) ≃+* k) := by
  let := (ZMod.castHom (dvd_refl p) k).toAlgebra
  let := (ZMod.castHom (dvd_refl p) (res (Qpbar p))).toAlgebra
  have := ff_closure hk p
  have := ff_closure (ff_res p) p
  exact ⟨(IsAlgClosure.equiv (ZMod p) _ _).toRingEquiv⟩

public theorem _root_.OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.AffineVanishing.assemblyStep
    [Rigidity] [EtCoherence] [SiteTower.Continuity.{1, 1, 0, 0, 0}]
    [ArtinComparison] [ZigComparison] [BettiVanishing] :
    AffineVanishing where
  van {k} _ _ hk {X} f d _ _ {l} _ hl a {i} hi := by
    let p := ringChar k
    have : Fact p.Prime := ⟨ff_prime hk⟩
    obtain ⟨e⟩ := ff_equiv hk p
    let j : qbar →+* Qpbar p := (IsAlgClosed.lift (R := ℚ)).toRingHom
    have h : ¬ p ∣ l^a := by
      rw [← CharP.cast_eq_zero_iff k p, Nat.cast_pow]
      exact pow_ne_zero _ hl
    exact van_slot (ValuationBase.alg j) qbar.val.toRingHom e f d h hi

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Tubes
