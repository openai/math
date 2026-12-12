module

import OAI.NumberTheory.Transcendence.Geo.An.Eval
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative

open AlgebraicGeometry Matrix Curves Filter KaehlerDifferential
open scoped Topology Polynomial LaurentSeries

variable {A B : Type} [CommRing A] [CommRing B]
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

attribute [local instance 2500] Ring.toIntAlgebra

open Topology Polynomial

lemma rv_ext {x y : Pt A} (h : x.toRingHom = y.toRingHom) : x = y :=
  Sp.ptEquiv.injective h

lemma pi_rv (f : A →+* B) (x : Pt B) :
    (pi f x).toRingHom = x.toRingHom.comp f := by
  simp [pi]

abbrev send (f : A →+* B) {x y} : Wire x y → Wire (pi f x) (pi f y) :=
  (EtSite.map (Sp.map f)).sendPath

lemma send_walk [EtaleAnFacts] (f : A →+* B) {x y} (p : πpath x y) :
    send f (walkWire p) = walkWire (p.map (pi f)) := by
  exact (Arch.sendPath_path (ContinuousMap.id _) p (Sp.map f)).trans
    (Arch.path_map (pi f) (ContinuousMap.id _) p).symm

def forms (f : A →+* B) : Ω[A⁄ℤ] →+ Ω[B⁄ℤ] :=
  letI := f.toAlgebra
  (KaehlerDifferential.map ℤ ℤ A B).toAddMonoidHom

lemma forms_d (f : A →+* B) (a : A) :
    forms f (D ℤ A a) = D ℤ B (f a) :=
  letI := f.toAlgebra
  map_D ..

lemma forms_smul (f : A →+* B) (a : A) (w) :
    forms f (a • w) = f a • forms f w :=
  letI := f.toAlgebra
  ((KaehlerDifferential.map ℤ ℤ A B).map_smul a w).trans
    (IsScalarTower.algebraMap_smul (R := A) (A := B) a _).symm

lemma Velocity.pull {c t v} (h : Velocity c t v) (f : A →+* B) :
    Velocity (pi f ∘ c) t (v.comp (forms f)) where
  cont := (pi f).continuous.continuousAt.comp h.cont
  smul a w := by simp [forms_smul, h.smul, pi_rv]
  deriv a := by simpa [pi_rv, forms_d] using h.deriv (f a)

def Core.pull (X : Core A n) (f : A →+* B) : Core B n where
  frame := X.frame ∘ pi f
  W := X.W.map (forms f)
  tr p := X.tr (p.map (pi f))
  tr_refl x := X.tr_refl (pi f x)
  tr_trans p q := by simp [X.tr_trans]

def Deck.pull (X : Deck A n) (f : A →+* B) : Deck B n where
  toCore := X.toCore.pull f
  chart x := by
    obtain ⟨U,g,hx,c⟩ := X.chart (pi f x)
    refine ⟨pi f ⁻¹' U,g ∘ pi f,hx,?_⟩
    exact {
      opens := c.opens.preimage (pi f).continuous
      flat := fun p => c.flat (p.map (pi f).continuous)
      cont := fun hy => (c.cont hy).comp (pi f).continuous.continuousAt
      deriv := fun v => c.deriv (v.pull f)
    }

def System.pull (X : System A n) (f : A →+* B) : System B n where
  toDeck := X.toDeck.pull f
  sweep p := X.sweep (send f p)
  sweep_refl x := by rw [send, Geom.sendPath_refl]; exact X.sweep_refl (pi f x)
  sweep_trans p q := by
    rw [send, Geom.sendPath_trans]
    exact X.sweep_trans (send f p) (send f q)
  cont := X.cont.comp (Geom.continuous_sendPath _)
  walk p := by rw [send_walk]; exact X.walk _

lemma velocity_iff (c : ℂ → Pt A) (t) :
    (∃ v, Velocity c t v) ↔ ∀ a, DifferentiableAt ℂ (fun z => (c z).toRingHom a) t := by
  refine ⟨fun ⟨v,h⟩ a => (h.deriv a).differentiableAt, fun h => ?_⟩
  let d : A →+ ℂ :=
    { toFun := fun a => deriv (fun z => (c z).toRingHom a) t
      map_zero' := by simp
      map_add' := fun a b => by
        simpa using (h (a+b)).hasDerivAt.unique
          (((h a).hasDerivAt.add (h b).hasDerivAt).congr_of_eventuallyEq
            (Eventually.of_forall fun z => map_add ..)) }
  let := (c t).toRingHom.toAlgebra
  let v := (Derivation.mk' d.toIntLinearMap (fun a b => by
    show d (a*b) = (c t).toRingHom a * d b + (c t).toRingHom b * d a
    rw [add_comm, mul_comm _ (d a)]
    exact (h (a*b)).hasDerivAt.unique
      (((h a).hasDerivAt.mul (h b).hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun z => map_mul ..)))).liftKaehlerDifferential
  refine ⟨v.toAddMonoidHom, ?_, v.map_smul, fun a => ?_⟩
  · exact (Sp.isEmbedding_toRingHom A).continuousAt_iff.mpr
      (continuousAt_pi.mpr fun a => (h a).continuousAt)
  · have : v.toAddMonoidHom (D ℤ A a) = d a := by
      change v (D ℤ A a) = d a
      dsimp only [v]
      rw [Derivation.liftKaehlerDifferential_comp_D]
      rfl
    rw [this]
    exact (h a).hasDerivAt

namespace Screen
variable (L : Screen B)

def lift (f : B →+* A) (w : A) (h : IsUnit (L.Δ.eval₂ f w)) : L.R →+* A :=
  IsLocalization.Away.lift L.Δ (g := eval₂RingHom f w) h

abbrev locPoly : B[X] →+* L.R := algebraMap B[X] L.R

lemma locPoly_C (a) : L.locPoly (C a) = L.loc a :=
  (IsScalarTower.algebraMap_apply B B[X] L.R a).symm

lemma lift_locPoly (f : B →+* A) (w h P) :
    L.lift f w h (L.locPoly P) = P.eval₂ f w :=
  IsLocalization.Away.lift_eq (g := eval₂RingHom f w) ..

@[simp]
lemma lift_loc (f : B →+* A) (w h a) :
    L.lift f w h (L.loc a) = f a := by
  rw [← locPoly_C, lift_locPoly, eval₂_C]

@[simp]
lemma lift_z (f : B →+* A) (w h) :
    L.lift f w h L.z = w :=
  (lift_locPoly ..).trans (eval₂_X ..)

lemma ringHom_ext {f g : L.R →+* A}
    (h : ∀ a, f (L.loc a) = g (L.loc a))
    (hz : f L.z = g L.z) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers L.Δ) (Polynomial.ringHom_ext
    (fun a => by rw [RingHom.comp_apply,RingHom.comp_apply,locPoly_C]; exact h _) hz)

def pt (b : Pt B) (w : ℂ) (h : L.Δ.eval₂ b.toRingHom w ≠ 0) : Pt L.R :=
  Sp.pt (L.lift b.toRingHom w h.isUnit)

lemma base_rv (x : Pt L.R) :
    (L.base x).toRingHom = x.toRingHom.comp L.loc := pi_rv ..

lemma rv_loc (x : Pt L.R) (a) :
    x.toRingHom (L.loc a) = (L.base x).toRingHom a :=
  (DFunLike.congr_fun (L.base_rv x) a).symm

lemma ext_pt {x y : Pt L.R} (hb : L.base x = L.base y)
    (hz : L.coord x = L.coord y) : x = y :=
  rv_ext (L.ringHom_ext (fun a => by rw [rv_loc, rv_loc, hb]) hz)

@[simp] lemma base_pt (b w h) : L.base (L.pt b w h) = b := by
  apply rv_ext
  ext
  simp [base_rv, pt]

@[simp] lemma coord_pt (b w h) : L.coord (L.pt b w h) = w := by
  simp [coord,pt]

lemma rv_locPoly (x : Pt L.R) (P : B[X]) :
    x.toRingHom (L.locPoly P) = P.eval₂ (L.base x).toRingHom (L.coord x) :=
  DFunLike.congr_fun (show x.toRingHom.comp L.locPoly = eval₂RingHom _ _ from
    Polynomial.ringHom_ext (by simp [locPoly_C, rv_loc]) (eval₂_X ..).symm) P

lemma Δ_unit : IsUnit (L.locPoly L.Δ) := IsLocalization.Away.algebraMap_isUnit ..

lemma reg (x : Pt L.R) :
    L.Δ.eval₂ (L.base x).toRingHom (L.coord x) ≠ 0 := by
  rw [← rv_locPoly]
  exact (L.Δ_unit.map x.toRingHom).ne_zero

lemma z_unit : IsUnit L.z :=
  isUnit_of_dvd_unit (map_dvd L.locPoly (X_dvd_iff.mpr L.zero)) L.Δ_unit

lemma coord_ne (x : Pt L.R) : L.coord x ≠ 0 :=
  (L.z_unit.map x.toRingHom).ne_zero

lemma coord_cont : Continuous L.coord := Sp.continuous_toRingHom_apply ..

lemma opens : IsOpen {x : Pt B × ℂ | L.Δ.eval₂ x.1.toRingHom x.2 ≠ 0} := by
  refine isOpen_ne_fun ?_ continuous_const
  simp only [eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun _ _ =>
    (Sp.continuous_toRingHom continuous_fst _).mul (continuous_snd.pow _)

lemma embedding :
    IsOpenEmbedding fun x => (L.base x, L.coord x) := by
  refine ⟨⟨?_, fun x y h => ext_pt L (congrArg Prod.fst h) (congrArg Prod.snd h)⟩, ?_⟩
  · let g (x : Pt B × ℂ) := Sp.pt (eval₂RingHom x.1.toRingHom x.2)
    have : IsOpenImmersion (Sp.map L.locPoly) := IsOpenImmersion.of_isLocalization L.Δ
    refine IsInducing.of_comp (L.base.continuous.prodMk L.coord_cont)
      (g := g) (Sp.continuous_pt fun P => ?_) ?_
    · simp only [coe_eval₂RingHom, eval₂_eq_sum_range]
      exact continuous_finsetSum _ fun _ _ =>
        (Sp.continuous_toRingHom continuous_fst _).mul (continuous_snd.pow _)
    · convert (Sp.map L.locPoly).isOpenEmbedding_pt.isInducing using 1
      ext1 x
      exact rv_ext (by ext <;> simp [g, rv_locPoly])
  · convert L.opens using 1
    ext ⟨b,w⟩
    exact ⟨by rintro ⟨x,h⟩; cases h; exact L.reg x, fun h => ⟨L.pt b w h, by simp⟩⟩

lemma forms_bc :
    IsBaseChange L.R (KaehlerDifferential.map ℤ ℤ B[X] L.R) :=
  letI : Algebra.FormallyEtale B[X] L.R := .of_isLocalization (Submonoid.powers L.Δ)
  isBaseChange_of_formallyEtale ..

def dz : Ω[L.R⁄ℤ] →ₗ[L.R] L.R :=
  L.forms_bc.lift ((Algebra.linearMap B[X] L.R).comp
    ((derivative' (R := B)).restrictScalars ℤ).liftKaehlerDifferential)

lemma dz_locPoly (P) :
    L.dz (D ℤ L.R (L.locPoly P)) = L.locPoly (derivative P) := by
  unfold dz locPoly
  rw [← map_D ℤ ℤ, IsBaseChange.lift_eq, LinearMap.comp_apply,
    Derivation.liftKaehlerDifferential_comp_D]
  rfl

lemma dz_z : L.dz (D ℤ L.R L.z) = 1 := (L.dz_locPoly _).trans (by simp)

lemma dz_loc (a) : L.dz (D ℤ L.R (L.loc a)) = 0 := by
  rw [← locPoly_C, dz_locPoly]
  simp

end Screen

lemma velocity_loc {c : ℂ → Pt B} {t} (v : Ω[B⁄ℤ] →+ ℂ)
    (hs : ∀ a w, v (a • w) = (c t).toRingHom a * v w)
    [Algebra A B] (M : Submonoid A) [IsLocalization M B]
    (h : ∀ a : A, HasDerivAt (fun z => (c z).toRingHom (algebraMap A B a))
          (v (D ℤ B (algebraMap A B a))) t) : Velocity c t v := by
  suffices hd : ∀ b, HasDerivAt (fun z => (c z).toRingHom b)
      (v (D ℤ B b)) t from
    ⟨(Sp.isEmbedding_toRingHom B).continuousAt_iff.mpr
      (continuousAt_pi.mpr fun a => (hd a).continuousAt), hs, hd⟩
  intro b
  obtain ⟨⟨a,m⟩,hm⟩ := IsLocalization.surj M b
  have ne z : (c z).toRingHom (algebraMap A B m) ≠ 0 :=
    ((IsLocalization.map_units B m).map _).ne_zero
  change b * _ = algebraMap A B a at hm
  convert (h a).div (h m) (ne t) using 1 <;> try rfl
  · ext
    simp [← hm, ne]
  · dsimp only at hm
    rw [← hm, Derivation.leibniz, map_add, hs, hs, map_mul]
    field_simp [ne]
    ring

lemma Screen.velocity_dz (L : Screen B) {c : ℂ → Pt L.R} {t}
    (h : ∀ᶠ z in 𝓝 t, L.base (c z) = L.base (c t) ∧ L.coord (c z) = z) :
    Velocity c t ((c t).toRingHom.toAddMonoidHom.comp L.dz.toAddMonoidHom) := by
  apply velocity_loc _ _ (Submonoid.powers L.Δ)
  · intro P
    change HasDerivAt (fun z => (c z).toRingHom (L.locPoly P))
      ((c t).toRingHom (L.dz _)) _
    rw [L.dz_locPoly, L.rv_locPoly, h.self_of_nhds.2, ← eval_map, ← derivative_map]
    apply (Polynomial.hasDerivAt ..).congr_of_eventuallyEq
    filter_upwards [h] with z hz
    rw [L.rv_locPoly, hz.1, hz.2, eval_map]
  · intro a w
    simp

section Tags
variable [ConnectedSpace (PrimeSpectrum A)] [Nonempty (Pt A)]

/-- Also works for systems of frames or tuples. -/
lemma realize_labels {I : Type*} [Finite I]
    (s : ∀ {x y : Pt A}, Wire x y → Equiv.Perm I)
    (s_one : ∀ x, s (x := x) (y := x) (.refl _) = 1)
    (s_mul : ∀ {x y z} (p : Wire x y) (q : Wire y z), s (p.trans q) = s q * s p)
    (cont : ∀ x, IsLocallyConstant (s (x := x) (y := x))) :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra A D)
      (_ : Algebra.Etale A D) (_ : Module.Finite A D) (t : ∀ x : Pt A, I ≃ Sol x.toRingHom D),
      ∀ {x y} (p : Wire x y) (i), p.trSol (t x i) = t y (s p i) := by
  let x : Pt A := Classical.ofNonempty
  let f : Wire x x →* Equiv.Perm I := ⟨⟨s,s_one x⟩,fun p q => s_mul q p⟩
  obtain ⟨D,_,_,_,_,e,h⟩ := EtSite.realize f (cont x)
  let r (y) : Wire x y := (EtSite.path_nonempty ..).some
  refine ⟨D,_,_,inferInstance,inferInstance,fun y => ((s (r y)).symm.trans e).trans (r y).trSol, ?_⟩
  intro y z p i
  let g := ((r y).trans p).trans (r z).symm
  have hg : (r y).trans p = g.trans (r z) := by simp [g, Site.FPath.trans_assoc]
  have key := congrArg s hg
  rw [s_mul, s_mul] at key
  obtain ⟨i,rfl⟩ := (s (r y)).surjective i
  change p.trSol ((r y).trSol (e ((s (r y)).symm (s (r y) i)))) =
    (r z).trSol (e ((s (r z)).symm (s p (s (r y) i))))
  rw [Equiv.symm_apply_apply]
  rw [← Equiv.Perm.mul_apply (s p), key, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]
  have he := DFunLike.congr_fun (congrArg (fun p : Wire x z => Site.FPath.trSol (A := D) p) hg) (e i)
  simp only [Site.FPath.trSol_trans, Equiv.trans_apply,h] at he
  exact he

def glEntry (l : ℕ) [NeZero l] : GL n ZHat →* GL n (ZMod l) :=
  GeneralLinearGroup.map (ZHat.mod l)

lemma lc_entry (l : ℕ) [NeZero l] :
    IsLocallyConstant (glEntry (n := n) l) := by
  have : Continuous fun g : GL n ZHat => (glEntry l g).val :=
    Units.continuous_val.matrix_map (ZHat.continuous_mod _)
  exact (IsLocallyConstant.iff_eventually_eq _).mpr fun g =>
    (this.continuousAt.eventually
      (show ∀ᶠ z in 𝓝 (glEntry l g).val, z = _ by simp [nhds_discrete])
      ).mono fun h e => Units.val_injective e

lemma System.exists_tags (X : System A n) (l : ℕ) [NeZero l] :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra A D) (_ : Algebra.Etale A D)
      (_ : Module.Finite A D), Nonempty (Tags X l D) := by
  let f := MulAction.toPermHom (GL n (ZMod l)) (n → ZMod l)
  obtain ⟨D,_,_,_,_,e,h⟩ := realize_labels (A := A)
    (fun p => f (glEntry l (X.sweep p))) (by simp [X.sweep_refl]) (by simp [X.sweep_trans])
    (fun _ => ((lc_entry _).comp_continuous X.cont).comp f)
  exact ⟨D,_,_,inferInstance,inferInstance, ⟨e,fun p v => h p v⟩⟩

variable {D E : Type} [CommRing D] [Algebra A D] [Algebra.Etale A D] [Module.Finite A D]
  [CommRing E] [Algebra A E] [Algebra.Etale A E] [Module.Finite A E]

lemma full
    (f : ∀ x : Pt A, Sol x.toRingHom E → Sol x.toRingHom D)
    (hf : ∀ {x y} (p : Wire x y) (v), p.trSol (f x v) = f y (p.trSol v)) :
    ∃ m : D →ₐ[A] E, ∀ (x : Pt A) (v : Sol x.toRingHom E), v.comp m = f x v := by
  let x : Pt A := Classical.ofNonempty
  obtain ⟨m,h⟩ := EtSite.full (x := Arch.toGeomPt x) (f x) (fun _ _ => hf _ _)
  refine ⟨m, fun y v => ?_⟩
  obtain ⟨p⟩ := EtSite.path_nonempty (Arch.toGeomPt y) (Arch.toGeomPt x)
  exact p.trSol.injective (((p.trSol_comp ..).trans (h _)).trans (hf p v).symm)

end Tags

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative
