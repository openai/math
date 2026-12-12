module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.DSplit
public import OAI.NumberTheory.Transcendence.Modularity.LLC.DSpec
public import OAI.NumberTheory.Transcendence.Deep.Et.NearbyExcision
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.SmoothGeneric
import OAI.NumberTheory.Transcendence.Deep.PBC.Defect
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.LocalSurj


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Function

noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Et

section

variable [EtLocalBC.{0}] {X Y : Scheme.{0}} (f : X ⟶ Y)
  [QuasiCompact f] [QuasiSeparated f] (p : Y.GeomPt)

public lemma acyclicAt_loc' (A : Type) [AddCommGroup A] :
    AcyclicAt A f p ↔ (pull A (pullback.snd f p.locMap)).Qiso := by
  rw [acyclicAt_loc A p (IsPullback.of_hasPullback ..),
    ← pull_augMap (pullback.snd _ _)]
  have h := augMap_qiso A p.strict_loc
  exact ⟨h.cancel_right, fun q => q.comp h⟩

public lemma acyclicAt_ZMod {n : ℕ} (hn : 0 < n)
    (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → AcyclicAt (ZMod ℓ) f p) :
    AcyclicAt (ZMod n) f p := by
  rw [acyclicAt_loc']
  exact qiso_pull_zmod _ hn fun ℓ hp hd => (acyclicAt_loc' ..).mp (h ℓ hp hd)

end

public lemma acyclicAt_fraction [EtLocalBC.{0}] [EtLineLocalSurj]
    {R K : Type} [CommRing R] [StrictHenselian R] [IsDomain R] [IsIntegrallyClosed R]
    [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]
    {X Y : Scheme.{0}} {f : X ⟶ Y} {u : X ⟶ Sp K} {v : Y ⟶ Sp R}
    (sq : IsPullback f u v (Sp.map (algebraMap R K)))
    (p : Y.GeomPt) (h : v.SmoothAt p.center)
    {n : ℕ} [NeZero n] (hn : IsUnit (n : R)) :
    AcyclicAt (ZMod n) f p := by
  have : QuasiCompact f :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip inferInstance
  have : QuasiSeparated f :=
    MorphismProperty.of_isPullback (P := @QuasiSeparated) sq.flip inferInstance
  obtain ⟨U,hp,hU⟩ := h.nhds
  obtain ⟨x,hx⟩ := OverPoint.center_surjective (X := U.toScheme) ⟨_, hp⟩
  apply acyclicAt_ZMod _ _ (NeZero.pos _)
  intro ℓ hl hd
  obtain ⟨z⟩ := KummerRoot.nonempty_of_strict (isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) hn)
  have : Fact ℓ.Prime := ⟨hl⟩
  have s := IsPullback.of_hasPullback f U.ι
  have a := (acyclic_fraction K (ZMod ℓ)).smooth z.sp (s.paste_horiz sq.flip) x
  refine ((acyclicAt_etale _ s x).mp a).of_eq ?_
  change (x.push U.ι).center = _
  rw [OverPoint.center_push, hx]
  rfl

end Et

namespace Modularity.LLC.Split

open Deep Et Arith Arith.Local

variable {p q : Nat.Primes} {m n : Lvl} {g : GLAd}

instance : QuasiCompact (j q m) :=
  MorphismProperty.of_isPullback (P := @QuasiCompact) (j_sq ..).flip inferInstance

private abbrev sit (q m) : LocalSituation (whole q m) :=
  ⟨ZO q m, U q m, project q m, Fiber.base _ _ _, j q m, j_project ..⟩

private def point (x : SS q m) := wholeGeom x.pt

private abbrev tail (x : SS q m) : (sit q m).Tail (point x) :=
  .ofU _ _ (Tube.isPullback_inc x.pt)

private lemma centers : (fun x : SS q m => (point x).center) = SS.wh :=
  funext fun x => wholeGeom_center x.pt

private lemma cluster : ClosedCluster (point (q := q) (m := m)) where
  inj := centers.symm ▸ SS.wh_injective
  closed x := by rw [point, wholeGeom_center]; exact isClosed_wholePt ..
  witness := by
    let P : SchPair := ⟨special q m, ss q m, isClosed_ss ..⟩
    refine ⟨P.B, P.inc ≫ spInc q m, inferInstance,
      P.tuft_of_finite_boundary (Fiber.snd ..) (finite_ss ..), ?_⟩
    rw [centers]
    change _ = Set.range (spInc q m ∘ P.inc)
    rw [Set.range_comp, P.range_inc]
    exact (image_ss ..).symm

section
variable [EtLineLocalSurj] [EtLocalBC.{0}] [EtIntegralBC.{1}] [Strata]

private lemma localize (hne : q ≠ p) (hm : Safe q m) (r : ℕ) :
    LocalSituation.Localizes (ZMod (p.val ^ r)) (tail (q := q) (m := m)) := by
  refine LocalSituation.localizes _ cluster ?_ _
  rw [centers]
  intro y hy
  refine acyclicAt_fraction (j_sq ..) y (smoothAt q m hm hy) ?_
  apply isUnit_of_map_unit (algebraMap (OBar q) (kBar q))
  rw [map_natCast, Nat.cast_pow]
  exact IsUnit.pow _ (isUnit_iff_ne_zero.mpr fun h => hne (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp ((CharP.cast_eq_zero_iff _ q.val _).mp h))))

private abbrev tall (p q : Nat.Primes) (m : Lvl) (i : ℤ) :=
  ATower.pi fun x : SS q m => tower (tube x.pt) p i

private def pullT (p q : Nat.Primes) (m : Lvl) : (tower (U q m) p 1).Hom (tall p q m 1) :=
  .pi fun x => pullTower p 1 (Tube.inc x.pt)

private def actT (p q : Nat.Primes) (h : Dom m n g) : (tall p q m 1).Hom (tall p q n 1) :=
  .pi fun x => (pullTower _ _ (Tube.map (move h) 1 (y := (x.move h).pt) rfl)).comp (ATower.eval _ (x.move h))

private def delta (hne : q ≠ p) (hm : Safe q m) {i i' : ℤ} (e : i+1 = i') :
    (tall p q m i).Hom (tower (ZO q m) p i') where
  f r := (localize hne hm r).boundary e
  comm h v := (localize hne hm _).post_boundary (localize hne hm _) e ((ATower.base p).map h) v

private abbrev step12 : (1 : ℤ) + 1 = 2 := rfl

private lemma delta_act (hne : q ≠ p) (hm : Safe q m) (hn : Safe q n) (h : Dom m n g) :
    (pullTower _ _ (mv q (OBar q) h)).comp (delta hne hm step12) =
      (delta hne hn step12).comp (actT p q h) := by
  ext r v
  let a : (sit q n).Hom (sit q m) := ⟨mv q (OBar q) h, _, (j_mv q m h).symm⟩
  refine (localize hne hm r).pull_boundary (localize hne hn r) step12 a v ((actT p q h).f r v) ?_
  intro x
  let y := x.move h
  have hy : (move h).pt x.pt = y.pt := rfl
  let l : (point x).loc ⟶ (point y).loc := Tube.locMap (move h) hy
  let b : tube x.pt ⟶ tube y.pt := Tube.map (move h) 1 hy
  have hl : l ≫ (point y).locMap = (point x).locMap ≫ wholeMove q h :=
    OverPoint.mapLocTo_locMap _ _ _ (wholeGeom_push (move h) hy)
  have hb : (tail x).c.b ≫ a.b = b ≫ (tail y).c.b := by
    simpa [Fiber.xmap] using (Tube.map_inc (move h) (1 : inertia q) hy).symm
  obtain ⟨a',ha,hb'⟩ := (tail y).lift (tail x) a l (by
    rw [hl, show a.a ≫ (sit q m).z = (sit q n).z ≫ wholeMove q h from mv_project q m h,
      (tail x).cut.z.w_assoc]) b hb (Tube.map_fst ..)
  · refine ⟨y,a',ha, ?_, ?_⟩
    · rw [hb, hb']
    · rw [hb']; rfl

private lemma exact_left (hne : q ≠ p) (hm : Safe q m) :
    Exact (pullTower p 1 (j q m)).cx (pullT p q m).cx := by
  refine ATower.Hom.cx_exact_of_kerSurj _ _
    (fun r => (localize hne hm r).exact_mid one_ne_zero) ?_
  refine ATower.Hom.kerSurj_of_exact (delta hne hm (i := 0) rfl) _
    (fun r => (localize hne hm r).exact_left _ one_ne_zero) ?_
  intro r x
  choose y hy using fun i => tower_zero_surj _ (Nat.le_succ r) (x i)
  exact ⟨y, funext hy⟩

private lemma exact_right [EtFinite] (hne : q ≠ p) (hm : Safe q m) :
    Exact (pullT p q m).cx (delta hne hm step12).cx := by
  have : IsSFT (Fiber.snd (X m) (Qpbar q)) := ⟨⟩
  have hfin := finite_tower p 1 (Fiber.snd (X m) (Qpbar q))
  exact ATower.Hom.cx_exact _ _ fun r => (localize hne hm r).exact_right step12 one_ne_zero

end

@[expose] public section

section
variable (p) (i : ℤ) {X Y X' : Scheme.{0}}

abbrev HCX (X : Scheme.{0}) := (tower X p i).CX

def pullCX (f : X ⟶ Y) : HCX p i Y →ₗ[ℂ] HCX p i X := (pullTower p i f).cx

lemma pullCX_comp (f : X ⟶ Y) (g : Y ⟶ X') :
    pullCX p i (f ≫ g) = pullCX p i f ∘ₗ pullCX p i g := by simp [pullCX]

@[simp] lemma pullCX_id : pullCX p i (𝟙 X) = LinearMap.id := by simp [pullCX]

variable {X'' : Scheme.{0}} {f : X ⟶ Y} {g : Y ⟶ X'} {f' : X ⟶ X''} {g' : X'' ⟶ X'}

lemma pullCX_square (w : f ≫ g = f' ≫ g') (x) :
    pullCX p i f (pullCX p i g x) = pullCX p i f' (pullCX p i g' x) :=
  LinearMap.congr_fun (by rw [← pullCX_comp, w, pullCX_comp] :
    pullCX p i f ∘ₗ _ = pullCX p i f' ∘ₗ _) x

end

abbrev Special (p q : Nat.Primes) (i : ℤ) (m : Lvl) := HCX p i (Zk q m)

end

open scoped CScalar

attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg CxSh.sectionCx


private def tubeEq (p q : Nat.Primes) (m : Lvl) :
    (tall p q m 1).CX ≃ₗ[ℂ] Tube.Space p q m :=
  (ATower.piCX _).trans (LinearEquiv.piCongrRight fun _ => oneCEquiv _ p)

private lemma tubeEq_at (x : SS q m) (v) :
    tubeEq p q m v x = oneCEquiv _ p ((ATower.eval _ x).cx v) := rfl

private lemma tubeEq_act (h : Dom m n g) (v) :
    tubeEq p q n ((actT p q h).cx v) =
      Tube.action p h 1 (tubeEq p q m v) := by
  funext x
  rw [Tube.action_at p h _ _ x (y := x.move h) rfl, tubeEq_at, tubeEq_at, pullOneC_oneCEquiv,
    actT, ← LinearMap.comp_apply, ← ATower.Hom.comp_cx,
    ATower.Hom.eval_comp_pi, ATower.Hom.comp_cx, LinearMap.comp_apply]

variable [EtProperBaseChange.{0}]

private def geq (p q : Nat.Primes) (m : Lvl) :
    (HSys p).V m ≃ₗ[ℂ] HCX p 1 (U q m) :=
  (hEquiv p m).symm.trans (localOneC p (X m) q)

private lemma geq_h (x) : geq p q m (hEquiv p m x) = localOneC p _ _ x := by simp [geq]

private lemma geq_mv (h : Dom m n g) (x) :
    geq p q n ((HSys p).act h x) = pullCX p 1 (Fiber.xmap _ (move h)) (geq p q m x) := by
  obtain ⟨x,rfl⟩ := (hEquiv p m).surjective x
  rw [act_hEquiv, geq_h, geq_h]
  exact localOneC_pull ..

private lemma geq_gal (σ : GQp q) (x) :
    geq p q m (galRepSmall p m (loc q σ) x) =
      algebraMap ℤ_[p] ℂ (cycQ p (loc q σ)).val • pullCX p 1 (Fiber.gal _ _ σ) (geq p q m x) := by
  obtain ⟨x,rfl⟩ := (hEquiv p m).surjective x
  rw [galRepSmall_hEquiv, geq_h, geq_h]
  exact localOneC_gal ..

private lemma geq_res (x) :
    tubeEq p q m ((pullT p q m).cx (geq p q m x)) = Tube.res p q m x := by
  funext y
  obtain ⟨x,rfl⟩ := (hEquiv p m).surjective x
  rw [tubeEq_at, Tube.res_at, geq_h, hEquiv, pullOneC_oneCEquiv, Tube.qinc, pullTower_comp,
    ATower.Hom.comp_cx, pullT, ← LinearMap.comp_apply, ← ATower.Hom.comp_cx,
    ATower.Hom.eval_comp_pi, localOneC_apply]
  rfl

private def specialEq (p q : Nat.Primes) (m : Lvl) (i : ℤ) :
    HCX p i (ZO q m) ≃ₗ[ℂ] Special p q i m :=
  (pullTower p i (base ..)).cxEquiv fun r =>
    pull_qiso_pbc (base_sq q m (kBar q)) (isStrictCenter_closedPoint _)
      (isStrictCenter_closedPoint _) (IsLocalRing.comap_closedPoint (algebraMap (OBar q) (kBar q))) (_ ^ r) i

private lemma specialEq_mv (h : Dom m n g) (i) (x) :
    specialEq p q n i (pullCX p i (mv q (OBar q) h) x) =
      pullCX p i (mv q (kBar q) h) (specialEq p q m i x) :=
  pullCX_square _ _ (mv_base ..).symm x

private lemma specialEq_gal (σ : GQp q) (i) (x) :
    specialEq p q m i (pullCX p i (gal m (OBar q) σ) x) =
      pullCX p i (gal m (kBar q) σ) (specialEq p q m i x) :=
  pullCX_square _ _ (gal_base ..).symm x

public section

/-- Specialization map from the special model to generic cohomology.
Untwisted here; Tate twist in the Galois formula for H. -/
def spec (p q : Nat.Primes) (m : Lvl) : Special p q 1 m →ₗ[ℂ] (HSys p).V m :=
  (geq p q m).symm.toLinearMap ∘ₗ pullCX p 1 (j q m) ∘ₗ (specialEq p q m 1).symm.toLinearMap

private lemma geq_spec (x) :
    geq p q m (spec p q m (specialEq p q m 1 x)) = pullCX p 1 (j q m) x := by simp [spec]

variable (p q)

lemma spec_mv (h : Dom m n g) (x) :
    spec p q n (pullCX p 1 (mv _ _ h) x) = (HSys p).act h (spec p q m x) := by
  obtain ⟨x,rfl⟩ := (specialEq p q m 1).surjective x
  apply (geq p q n).injective
  rw [← specialEq_mv, geq_spec, geq_mv, geq_spec]
  exact pullCX_square _ _ (j_mv ..).symm x

lemma gal_spec (σ : GQp q) (x) :
    galRepSmall p m (loc q σ) (spec p q m x) =
      algebraMap ℤ_[p] ℂ (cycQ p (loc q σ)).val • spec p q m (pullCX p 1 (gal _ _ σ) x) := by
  obtain ⟨x,rfl⟩ := (specialEq p q m 1).surjective x
  apply (geq p q m).injective
  rw [← specialEq_gal, map_smul, geq_gal, geq_spec, geq_spec, pullCX_square _ _ (j_gal ..)]

variable {p q} [EtLineLocalSurj] [EtLocalBC.{0}] [EtIntegralBC.{1}] [Strata]

/-- Exactness at generic cohomology. -/
theorem exact_spec (hne : q ≠ p) (hm : Safe q m) :
    Exact (spec p q m) (Tube.res p q m) := by
  intro x
  rw [← geq_res, LinearEquiv.map_eq_zero_iff, exact_left hne hm]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨_, (geq p q m).injective ((geq_spec y).trans hy)⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨y,rfl⟩ := (specialEq p q m 1).surjective y
    exact ⟨y, (geq_spec y).symm⟩

/-- Boundary map from H¹ of tubes into H² of special fiber. -/
def boundary (hne : q ≠ p) (hm : Safe q m) : Tube.Space p q m →ₗ[ℂ] Special p q 2 m :=
  (specialEq p q m 2).toLinearMap ∘ₗ (delta hne hm step12).cx ∘ₗ (tubeEq p q m).symm.toLinearMap

private lemma boundary_tubeEq (hne : q ≠ p) (hm : Safe q m) (x) :
    boundary hne hm (tubeEq p q m x) = specialEq p q m 2 ((delta hne hm step12).cx x) := by
  simp [boundary]

lemma boundary_mv (hne : q ≠ p) (hm : Safe q m) (hn : Safe q n) (h : Dom m n g) (v) :
    boundary hne hn (Tube.action p h 1 v) =
      pullCX p 2 (mv q (kBar q) h) (boundary hne hm v) := by
  obtain ⟨v,rfl⟩ := (tubeEq p q m).surjective v
  rw [← tubeEq_act, boundary_tubeEq, boundary_tubeEq, ← specialEq_mv]
  apply congrArg
  rw [pullCX, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← ATower.Hom.comp_cx, ← ATower.Hom.comp_cx, delta_act hne hm hn h]

theorem exact_boundary [EtFinite] (hne : q ≠ p) (hm : Safe q m) :
    Exact (Tube.res p q m) (boundary hne hm) := by
  intro x
  obtain ⟨x,rfl⟩ := (tubeEq p q m).surjective x
  rw [boundary_tubeEq, LinearEquiv.map_eq_zero_iff, exact_right]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨y,rfl⟩ := (geq p q m).surjective y
    exact ⟨y, (geq_res y).symm⟩
  · rintro ⟨y,hy⟩
    exact ⟨_, (tubeEq p q m).injective ((geq_res y).trans hy)⟩

end

end Modularity.LLC.Split
end OAI.NumberTheory.Transcendence

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

namespace Ksup

/-- Middle arrow restricts to a bijection on cuspidal vectors, if both
outer terms in an exact sequence have none. -/
lemma bijOn_exact {q : Nat.Primes} (V : Rep ℂ (GLq.K q)) (W : Rep ℂ (GLq.K q))
    (X : Rep ℂ (GLq.K q)) (Y : Rep ℂ (GLq.K q))
    (a : V →ₗ[ℂ] W) (b : W →ₗ[ℂ] X) (c : X →ₗ[ℂ] Y)
    (ac : ∀ k x, a (V.ρ k x) = W.ρ k (a x))
    (bc : ∀ k x, b (W.ρ k x) = X.ρ k (b x))
    (cc : ∀ k x, c (X.ρ k x) = Y.ρ k (c x))
    (hab : Exact a b) (hbc : Exact b c)
    (hV : V.IsSmooth) (hW : W.IsSmooth)
    (v : ∀ x ∈ Ksup V, x = (0 : V)) (y : ∀ x ∈ Ksup Y, x = (0 : Y)) :
    Set.BijOn b (Ksup W) (Ksup X) := by
  refine ⟨fun _ => map' W X b bc, ?_, ?_⟩
  · intro x hx x' hx' e
    obtain ⟨z,hz,he⟩ := lift' V W a ac hV (sub_mem hx hx')
      ((hab _).mp (by rw [map_sub, e, sub_self]))
    rw [v z hz, map_zero] at he
    exact sub_eq_zero.mp he.symm
  · intro x hx
    exact lift' W X b bc hW hx ((hbc _).mp (y _ (map' X Y c cc hx)))

end Ksup

namespace Split
open Arith Arith.Local

abbrev specialSys (p q : Nat.Primes) (a : ℤ) : MovSys Lvl where
  V := Special p q a
  act h := pullCX p a (mv q (kBar q) h)
  act_K _ _ hg := (congrArg (pullCX p a) (mv_trivial _ _ _ hg)).trans (pullCX_id ..)
  act_mul _ _ := by rw [← pullCX_comp, mv_comp]

abbrev specialK (p : Nat.Primes) {q : Nat.Primes} {d} (i : DLvl q d) (a : ℤ) :=
  ((specialSys p q a).depth q d).levelK i

variable [EtLineLocalSurj] [EtLocalBC.{0}] [EtIntegralBC.{1}] [Strata] [EtProperBaseChange.{0}] [EtFinite]

lemma bijOn {p q : Nat.Primes} (hne : q ≠ p) {d} (i : DLvl q d)
    (h : ∀ a : ℤ, a ≠ 0 → ∀ x ∈ Ksup (specialK p i a), x = (0 : specialK p i a)) :
    Set.BijOn (Tube.res p q i)
      (Ksup (((HSys p).depth q d).levelK i))
      (Ksup ((SSsys p q d).levelK i)) :=
  Ksup.bijOn_exact (specialK p i 1) (((HSys p).depth q d).levelK i) ((SSsys p q d).levelK i) (specialK p i 2)
    (spec p q i) (Tube.res p q i) (boundary hne i.safe)
    (fun k => spec_mv p q (.singleK i k))
    (fun k => Tube.res_act p (.singleK i k))
    (fun k => boundary_mv hne i.safe i.safe (.singleK i k))
    (exact_spec hne i.safe) (exact_boundary hne i.safe)
    (MovSys.levelK_smooth _ _) (MovSys.levelK_smooth _ _)
    (h 1 one_ne_zero) (h 2 (by decide))

end Split
end OAI.NumberTheory.Transcendence.Modularity.LLC
