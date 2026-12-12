module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.CBridge
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CReflection
public import OAI.NumberTheory.Transcendence.Modularity.LLC.TBridge

/-!
# Comparison package

Construction by transfer from generic étale cohomology using
Artin comparison and Betti periods. Limits on the parabolic
side are simply coordinatewise on loops. The complex comparison
is by scalar extension of the adic comparison; compatibility
with conjugation throughout.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Uniformization.Bridge
open Deep Arith Arith.Local Pat
open scoped TensorProduct CScalar
variable (p : Nat.Primes) {m n : Lvl} {g : GLAd}

section
variable {R V W : Type*} [CommRing R] [AddCommGroup V] [AddCommGroup W]
  [Module R V] [Module R W]

def transfer (e : V ≃ₗ[R] W) (ρ : Representation R GQ V) : Representation R GQ W :=
  (e.conjAlgEquiv R).toAlgHom.toMonoidHom.comp ρ

lemma transfer_apply (e : V ≃ₗ[R] W) (ρ : Representation R GQ V) (σ x) :
    transfer e ρ σ (e x) = e (ρ σ x) :=
  congrArg (fun y => e (ρ σ y)) (e.symm_apply_apply x)

end

abbrev tower (m) := etOne p (X m)

abbrev gal (m) := galOne p (X m)

abbrev pull (h : Dom m n g) := Et.pullTower p 1 (Fiber.xmap qbar (move h))

abbrev R (i : ℕ) := ZMod (p.val ^ i)

abbrev cast {i j : ℕ} (h : i ≤ j) : R p j →+* R p i :=
  ZMod.castHom (pow_dvd_pow p.val h) _

abbrev Layer (m i) := Et.cohom (R p i) (Fiber (X m) qbar) 1

def resRep (m i) : Representation (R p i) GQ (Layer p m i) where
  toFun σ := AddMonoidHom.toZModLinearMap _ ((gal p m σ).f i)
  map_one' := by rw [gal, galOne_one]; rfl
  map_mul' σ τ := by rw [gal, galOne_mul]; rfl

def limRep (m) : Representation ℤ_[p] GQ (tower p m).Lim where
  toFun σ := (gal p m σ).lim
  map_one' := by rw [gal, galOne_one]; rfl
  map_mul' σ τ := by rw [gal, galOne_mul]; rfl

abbrev reduction (i) : ℤ_[p] →+* R p i := PadicInt.toZModPow i

lemma unique (i) (φ : ℤ_[p] →+* R p i) : φ = reduction p i := by
  have inst (A : ATower.{0} p) :
      IsHausdorff (IsLocalRing.maximalIdeal ℤ_[p]) (A i) := inferInstance
  let : IsHausdorff (IsLocalRing.maximalIdeal ℤ_[p]) (R p i) :=
    inst (ATower.base p)
  ext x
  have e : φ (x • 1) = x • φ 1 := adic_smul φ.toAddMonoidHom _ _
  rw [map_one, smul_eq_mul, mul_one, ATower.smul_base_coeff, mul_one] at e
  exact e

section Par
variable {H : Subgroup GLAd}

lemma cast_map {i j : ℕ} (h : i ≤ j) (x : Par H ℤ_[p]) :
    Par.map (cast p h) (Par.map (reduction p j) x) = Par.map (reduction p i) x :=
  Par.ext fun _ _ _ => PadicInt.cast_toZModPow i j h _

lemma separate {x y : Par H ℤ_[p]}
    (he : ∀ i, Par.map (reduction p i) x = Par.map (reduction p i) y) : x = y :=
  Par.ext fun g a _ => PadicInt.ext_of_toZModPow.mp fun i =>
    congrArg (fun z => z.val (a, g)) (he i)

lemma restore (x : ∀ i, Par H (R p i))
    (h : ∀ i j, ∀ h : i ≤ j, Par.map (cast p h) (x j) = x i) :
    ∃ y, ∀ i, Par.map (reduction p i) y = x i := by
  let f (t : Ind) : (ATower.base p).Lim :=
    ⟨fun i => (x i).val t, fun h' => congrArg (fun z => z.val t) (h _ _ h')⟩
  have hf : IsPar H f :=
    { mul ha hb := ATower.Lim.ext fun i => (x i).prop.mul ha hb
      level ha k hk := ATower.Lim.ext fun i => (x i).prop.level ha k hk
      conj ha b := ATower.Lim.ext fun i => (x i).prop.conj ha b
      upper ha e := ATower.Lim.ext fun i => (x i).prop.toParData.upper ha e
      support ha := ATower.Lim.ext fun i => (x i).prop.support ha }
  let e := LinearEquiv.ofBijective _ (ATower.baseLift_bijective p)
  exact ⟨⟨_, hf.map e.symm⟩, fun i => Par.ext fun g a _ =>
    congrArg (fun z => z.val i) (e.apply_symm_apply (f (a, g)))⟩

end Par

variable [ArtinKit] [Model] [Betti.AnRegular]

/-! Finite layers. -/

def res (m i) : Layer p m i ≃ₗ[R p i] Par (K m) (R p i) :=
  (LinearEquiv.ofBijective
    (AddMonoidHom.toZModLinearMap _ (M := (Layer p m i))
      (M₁ := Betti.cohom (R p i) (Surface m) 1) ((ebOne p (X m)).f i))
    (ebOne_bijective p _ i)).trans (periods m _)

lemma res_apply (m i x) :
    res p m i x = periods m _ ((ebOne p (X m)).f i x) := rfl

lemma res_cast {i j : ℕ} (h : i ≤ j) (x) :
    Par.map (cast p h) (res p m j x) = res p m i ((tower p m).map h x) := by
  rw [res_apply, ← periods_coeff, res_apply, ← ATower.Hom.comm]

lemma res_pull [Tracks] (h : Dom m n g) (i x) :
    res p n i ((pull p h).f i x) = Par.pull g h.2 (res p m i x) := by
  rw [res_apply, res_apply, ← periods_pull h]
  exact congrArg (fun F => periods n (R p i) (F.f i x)) (ebOne_pull p (move h))

lemma res_conj {a} (ha : a ∈ loop (K m) g) (i x) :
    (res p m i ((gal p m conjQ).f i x)).val (a, g) =
      -(res p m i x).val (flip a, reflection*g) := by
  rw [res_apply, res_apply, ← periods_conj (conjC (X m)) (fun _ => rfl) _ ha]
  refine Eq.trans (congrArg (fun F => (periods m (R p i) (F.f i x)).val (a, g))
    (ebOne_gal p (X m))) ?_
  exact congrArg (fun y => y.val (a, g))
    (map_neg (periods m (R p i))
      (Betti.pullH _ (conjC (X m)) 1 ((ebOne p (X m)).f i x)))

def resAction (m i) : Representation (R p i) GQ (Par (K m) (R p i)) :=
  transfer (res p m i) (resRep p m i)

lemma resAction_apply (m i σ x) :
    resAction p m i σ (res p m i x) = res p m i ((gal p m σ).f i x) :=
  transfer_apply (res p m i) (resRep p m i) _ _

lemma resAction_pull [Tracks] (h : Dom m n g) (i σ x) :
    resAction p n i σ (Par.pull g h.2 x) = Par.pull g h.2 (resAction p m i σ x) := by
  obtain ⟨y, rfl⟩ := (res p m i).surjective x
  rw [← res_pull p h, resAction_apply, resAction_apply, ← res_pull p h]
  exact congrArg (fun F => res p n i (F.f i y)) (galOne_pull p (move h) σ)

/-! Inverse limit. -/

def lift (m) : Par (K m) ℤ_[p] →ₗ[ℤ_[p]] (tower p m).Lim :=
  adicLinear p <| ATower.liftAdd (fun i =>
    (res p m i).symm.toLinearMap.toAddMonoidHom.comp (Par.map (reduction p i)).toAddMonoidHom)
    fun {i j} h x => by
      change (tower p m).map h ((res p m j).symm (Par.map (reduction p j) x)) =
        (res p m i).symm (Par.map (reduction p i) x)
      apply (res p m i).injective
      rw [← res_cast, LinearEquiv.apply_symm_apply, cast_map, LinearEquiv.apply_symm_apply]

lemma lift_res (m x i) :
    res p m i (lift p m x i) = Par.map (reduction p i) x :=
  (res p m i).apply_symm_apply _

lemma bijective (m) : Function.Bijective (lift p m) := by
  constructor
  · intro x y h; apply separate p; intro i; rw [← lift_res, ← lift_res, h]
  · intro x
    obtain ⟨y, hy⟩ := restore p (fun i => res p m i (x i)) (by
      intro i j h; rw [res_cast, x.compat])
    refine ⟨y, ATower.Lim.ext fun i => (res p m i).injective ?_⟩
    rw [lift_res, hy]

def adic (m) : (tower p m).Lim ≃ₗ[ℤ_[p]] Par (K m) ℤ_[p] :=
  (LinearEquiv.ofBijective _ (bijective p m)).symm

lemma adic_res (m x i) :
    Par.map (reduction p i) (adic p m x) = res p m i (x i) := by
  rw [← lift_res, show lift p m (adic p m x) = x from (adic p m).symm_apply_apply x]

lemma adic_pull [Tracks] (h : Dom m n g) (x) :
    adic p n ((pull p h).lim x) = Par.pull g h.2 (adic p m x) :=
  separate p fun i => by rw [Par.map_pull, adic_res, adic_res]; exact res_pull p h i _

lemma adic_conj {a} (ha : a ∈ loop (K m) g) (x) :
    (adic p m ((gal p m conjQ).lim x)).val (a, g) =
      -(adic p m x).val (flip a, reflection*g) := by
  refine PadicInt.ext_of_toZModPow.mp fun i => ?_
  rw [map_neg]
  change (Par.map (reduction p i) (adic p m _)).val (a, g) =
    -(Par.map (reduction p i) (adic p m x)).val (flip a, reflection*g)
  rw [adic_res, adic_res]; exact res_conj p ha i _

def adicAction (m) : Representation ℤ_[p] GQ (Par (K m) ℤ_[p]) :=
  transfer (adic p m) (limRep p m)

lemma adicAction_apply (m σ x) :
    adicAction p m σ (adic p m x) = adic p m ((gal p m σ).lim x) :=
  transfer_apply (adic p m) (limRep p m) _ _

lemma adicAction_res (m i σ x) :
    resAction p m i σ (Par.map (reduction p i) x) =
      Par.map (reduction p i) (adicAction p m σ x) := by
  obtain ⟨y, rfl⟩ := (adic p m).surjective x
  rw [adic_res, resAction_apply, adicAction_apply, adic_res]; rfl

lemma adicAction_pull [Tracks] (h : Dom m n g) (σ x) :
    adicAction p n σ (Par.pull g h.2 x) = Par.pull g h.2 (adicAction p m σ x) :=
  separate p fun i => by
    rw [Par.map_pull, ← adicAction_res, Par.map_pull, ← adicAction_res, resAction_pull p h]

/-! Scalar extension. -/

def cx (m) : (tower p m).CX ≃ₗ[ℂ] Par (K m) ℂ :=
  (LinearEquiv.baseChange _ _ _ _ (adic p m)).trans (Par.tensorIso _ _ _ (K_co m).isOpen)

lemma cx_tmul (m) (r : ℂ) (x : (tower p m).Lim) :
    cx p m (r ⊗ₜ x) = r • Par.map (algebraMap ℤ_[p] ℂ) (adic p m x) := by
  rw [cx, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, Par.tensorIso_tmul]

lemma cx_pull [Tracks] (h : Dom m n g) (x) :
    cx p n ((pull p h).cx x) = Par.pull g h.2 (cx p m x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ i j => rw [map_add, map_add, i, j, map_add, map_add]
  | tmul => rw [ATower.Hom.cx_tmul, cx_tmul, cx_tmul, adic_pull, Par.map_pull, map_smul]

lemma cx_conj {a} (ha : a ∈ loop (K m) g) (x) :
    (cx p m ((gal p m conjQ).cx x)).val (a, g) =
      -(cx p m x).val (flip a, reflection*g) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ i j =>
    simp only [map_add, Submodule.coe_add, Pi.add_apply, i, j, neg_add]
  | tmul =>
    rw [ATower.Hom.cx_tmul, cx_tmul, cx_tmul]
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, Par.map_apply,
      adic_conj p ha, map_neg, smul_neg]

def cxAction (m) : Representation ℂ GQ (Par (K m) ℂ) :=
  transfer (cx p m) (galOneC p (X m))

lemma cxAction_apply (m σ x) :
    cxAction p m σ (cx p m x) = cx p m (galOneC p (X m) σ x) :=
  transfer_apply (cx p m) (galOneC p (X m)) _ _

lemma cxAction_pull [Tracks] (h : Dom m n g) (σ x) :
    cxAction p n σ (Par.pull g h.2 x) = Par.pull g h.2 (cxAction p m σ x) := by
  obtain ⟨y, rfl⟩ := (cx p m).surjective x
  rw [← cx_pull p h, cxAction_apply, cxAction_apply, ← cx_pull p h]
  exact congrArg _ (galOneC_pull p (move h) σ y)

lemma cxAction_map (m σ x) :
    cxAction p m σ (Par.map (algebraMap ℤ_[p] ℂ) x) =
      Par.map (algebraMap ℤ_[p] ℂ) (adicAction p m σ x) := by
  obtain ⟨y, rfl⟩ := (adic p m).surjective x
  rw [adicAction_apply]
  simpa only [galOneC_def, ATower.Hom.cx_tmul, cx_tmul, one_smul] using
    cxAction_apply p m σ ((1:ℂ) ⊗ₜ y)

lemma cxAction_swap [Eichler.Complete] (m x i) :
    Eichler.package.es m (cxAction p m conjQ x) i = Eichler.package.es m x i.rev := by
  obtain ⟨y, rfl⟩ := (cx p m).surjective x
  rw [cxAction_apply]
  exact congrFun (Eichler.package_swap (fun _ _ ha => cx_conj p ha y)) i

/-! Repackage a finite layer to move from p^1 to p. -/

structure FinCmp (N : ℕ) (r : ℤ_[p] →+* ZMod N) where
  action (m : Lvl) : Representation (ZMod N) GQ (Par (K m) (ZMod N))
  pull {m n : Lvl} {g : GLAd} (h : Dom m n g) (σ x) :
    action n σ (Par.pull g h.2 x) = Par.pull g h.2 (action m σ x)
  compat (m : Lvl) (σ x) :
    action m σ (Par.map r x) = Par.map r (adicAction p m σ x)
  e (m : Lvl) : Et.cohom (ZMod N) (Fiber (X m) qbar) 1 ≃ₗ[ZMod N] Par (K m) (ZMod N)
  e_pull {m n : Lvl} {g : GLAd} (h : Dom m n g) (x) :
    e n (Et.pullH _ (Fiber.xmap qbar (move h)) 1 x) = Par.pull g h.2 (e m x)
  e_gal (m : Lvl) (σ x) :
    e m (r (cycQ p σ).val • Et.pullH _ (Fiber.galQ (X m) σ) 1 x) = action m σ (e m x)

variable [Tracks]

lemma finCmp (i) (r : ℤ_[p] →+* R p i) :
    Nonempty (FinCmp p (p.val ^ i) r) := by
  rw [unique p i r]
  exact ⟨{
    action := fun m => resAction p m i
    pull := fun h => resAction_pull p h i
    compat := fun m => adicAction_res p m i
    e := fun m => res p m i
    e_pull := fun h => res_pull p h i
    e_gal := fun m σ x => (resAction_apply p m i σ x).symm
  }⟩

lemma modCmp : Nonempty (FinCmp p p PadicInt.toZMod) := by
  have h : ∀ r, Nonempty (FinCmp p (p.val ^ 1) r) := finCmp p 1
  rw [pow_one] at h
  exact h _

theorem assemblyStepBridge [Eichler.Complete] : EtBridge := by
  intro p
  obtain ⟨F⟩ := modCmp p
  let G : GalPat p := {
    toES := Eichler.package
    adic := adicAction p
    mod := F.action
    cx := cxAction p
    adic_pull := adicAction_pull p
    mod_pull := F.pull
    cx_pull := cxAction_pull p
    mod_map := F.compat
    cx_map := cxAction_map p
    es_conj := cxAction_swap p
  }
  exact ⟨G, ⟨{
    mod := F.e
    mod_pull := F.e_pull
    mod_gal := F.e_gal
    cx := cx p
    cx_pull := cx_pull p
    cx_gal := fun m σ x => (cxAction_apply p m σ x).symm
  }⟩⟩

end OAI.NumberTheory.Transcendence.Modularity.LLC.Uniformization.Bridge
