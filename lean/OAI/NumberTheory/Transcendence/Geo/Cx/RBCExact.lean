module

public import OAI.NumberTheory.Transcendence.Geo.Cx.RBC
public import OAI.NumberTheory.Transcendence.Geo.Cx.TermBC
import OAI.NumberTheory.Transcendence.Geo.Cx.BackTowerExact
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Derived base change: criteria and dévissage

* For a bounded-above flat complex and termwise base change,
  we have `RBC`.
* If either cohomology is flat or the base extension itself is flat,
  `RBC` is equivalent to `HBC`.
* The criterion is invariant under quasi-isomorphisms, satisfies
  two-out-of-three for short exact sequences, is stable under fibers, etc.
-/

@[expose] public section
noncomputable section

universe r s

open Function
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Cx

variable {R : Type r} {S : Type s} [CommRing R] [CommRing S]
  {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  {X X' Y Y' : Cx} {i j k : ℤ}

/-! ## Cohomology with coefficients -/

namespace coeff

variable [X.Scalar R]

variable (R M X) in
def mkH (i) : M →ₗ[R] X.H i →ₗ[R] (coeff R M X).H i where
  toFun m := (incl R X m).HLinear (linear_incl _) i
  map_add' m n := by
    ext z
    obtain ⟨x,hx,rfl⟩ := cl_surj z
    simp [Hom.H_cl _ hx, cl_add (cycle_mk _ hx) (cycle_mk _ hx)]
  map_smul' r m := by
    ext z
    obtain ⟨x,hx,rfl⟩ := cl_surj z
    simp [Hom.H_cl _ hx, cl_smul _ (cycle_mk _ hx)]

variable (R M X) in
def toH (i) : M ⊗[R] X.H i →ₗ[R] (coeff R M X).H i :=
  TensorProduct.lift (mkH R M X i)

@[simp] lemma toH_tmul (m : M) (x : X.H i) :
    toH R M X i (m ⊗ₜ[R] x) = (incl R X m).H i x :=
  by rw [toH, TensorProduct.lift.tmul]; rfl

lemma toH_tmul_cl (m : M) {x : X.E i} (hx : X.Cycle x) :
    toH R M X i (m ⊗ₜ[R] X.cl x) = (coeff R M X).cl (mk R m x) := by
  rw [toH_tmul, Hom.H_cl _ hx, incl_f_apply]

variable (R M X) in
def onCycles (i) : M ⊗[R] X.cycleSub R i →ₗ[R] (coeff R M X).E i :=
  (X.cycleSub R i).subtype.lTensor M

@[simp] lemma onCycles_tmul (m : M) (x : X.cycleSub R i) :
    onCycles R M X i (m ⊗ₜ[R] x) = mk R m (x : X.E i) :=
  LinearMap.lTensor_tmul M (X.cycleSub R i).subtype m x

lemma cycle_onCycles (z : M ⊗[R] X.cycleSub R i) :
    (coeff R M X).Cycle (onCycles R M X i z) := by
  induction z with
  | tmul m x => rw [onCycles_tmul]; exact cycle_mk _ x.property
  | add _ _ hx hy => rw [map_add]; exact hx.add hy

lemma toH_clLinear (z : M ⊗[R] X.cycleSub R i) :
    toH R M X i ((X.clLinear R i).lTensor M z) =
      (coeff R M X).cl (onCycles R M X i z) := by
  induction z with
  | tmul m x =>
    rw [LinearMap.lTensor_tmul, onCycles_tmul]
    exact toH_tmul_cl m x.property
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add,
      cl_add (cycle_onCycles _) (cycle_onCycles _)]

lemma onCycles_dCycle (h : i+1=j) (z : M ⊗[R] X.E i) :
    onCycles R M X j ((X.dCycle R h).lTensor M z) = (coeff R M X).d h z := by
  change ((X.cycleSub R j).subtype.lTensor M) _ = _
  rw [← LinearMap.lTensor_comp_apply]
  rfl

variable (R M X) in
lemma toH_bijective [Module.Flat R M] (i) : Bijective (toH R M X i) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro u
    obtain ⟨z,rfl⟩ := LinearMap.lTensor_surjective M (X.clLinear_surjective R i) u
    have h := sub_add_cancel i 1
    rw [toH_clLinear, cl_eq_zero (cycle_onCycles z), bdry_iff h]
    rintro ⟨y,hy⟩
    have hi : Injective (onCycles R M X i) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
    exact (Module.Flat.lTensor_exact M (X.exact_dCycle_cl R h) z).mpr
      ⟨y,hi ((onCycles_dCycle h y).trans hy)⟩
  · intro c
    obtain ⟨x,hx,rfl⟩ := cl_surj c
    have : Exact (onCycles R M X i) ((coeff R M X).d rfl) :=
      Module.Flat.lTensor_exact M (X.exact_cycle_d R rfl)
    obtain ⟨z,rfl⟩ := (this x).mp hx
    exact ⟨_, toH_clLinear z⟩

lemma mapLeft_toH (g : M →ₗ[R] N) (z : M ⊗[R] X.H i) :
    (mapLeft g X).H i (toH R M X i z) = toH R N X i (g.rTensor _ z) := by
  induction z with
  | add => simp [*]
  | tmul m u =>
    obtain ⟨x,hx,rfl⟩ := cl_surj u
    rw [LinearMap.rTensor_tmul, toH_tmul_cl _ hx, toH_tmul_cl _ hx,
      Hom.H_cl _ (cycle_mk _ hx), mapLeft_mk]

variable [X'.Scalar R] {f : X ⟶ₖ X'}

lemma mapRight_toH (hf : f.Linear R) (z : M ⊗[R] X.H i) :
    (mapRight M hf).H i (toH R M X i z) =
      toH R M X' i ((f.HLinear hf i).lTensor M z) := by
  induction z with
  | add => simp [*]
  | tmul m u =>
    obtain ⟨x,hx,rfl⟩ := cl_surj u
    rw [LinearMap.lTensor_tmul, Hom.HLinear_apply, Hom.H_cl _ hx,
      toH_tmul_cl _ hx, toH_tmul_cl _ (hx.map _),
      Hom.H_cl _ (cycle_mk _ hx), mapRight_mk]

variable (M) [Module.Flat R M]

lemma qiso_mapRight (hf : f.Linear R) (hq : f.Qiso) : (mapRight M hf).Qiso := by
  intro i
  rw [← (toH_bijective R M X i).of_comp_iff]
  have h : (mapRight M hf).H i ∘ toH R M X i =
      toH R M X' i ∘ (f.HLinear hf i).lTensor M :=
    funext (mapRight_toH hf)
  rw [h]
  exact (toH_bijective R M X' i).comp
    ⟨Module.Flat.lTensor_preserves_injective_linearMap _ (hq i).1,
      LinearMap.lTensor_surjective _ (hq i).2⟩

lemma shortExact_mapRight {Y : Cx} [Y.Scalar R] {g : X' ⟶ₖ Y}
    (hf : f.Linear R) (hg : g.Linear R) (h : ShortExact f g) :
    ShortExact (mapRight M hf) (mapRight M hg) where
  inj i := Module.Flat.lTensor_preserves_injective_linearMap (f.fLinear hf i) (h.inj i)
  surj i := LinearMap.lTensor_surjective (g := g.fLinear hg i) M (h.surj i)
  exact i := Module.Flat.lTensor_exact M (f := f.fLinear hf i) (g := g.fLinear hg i) (h.exact i)

end coeff

/-! ## Tor-vanishing input -/

namespace Res

variable (P : Res R N)

lemma flat_left_of_exact {L : Type*} [AddCommGroup L] [Module R L]
    [Module.Flat R M] [Module.Flat R N]
    (i : L →ₗ[R] M) (q : M →ₗ[R] N)
    (hi : Injective i) (hq : Surjective q) (he : Exact i q) :
    Module.Flat R L := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro A B _ _ _ _ f hf
  have h (z) : f.rTensor M (i.lTensor A z) = i.lTensor B (f.rTensor L z) := by
    induction z with
    | tmul => simp
    | add => simp [*]
  intro x y e
  apply LinearMap.lTensor_injective_of_exact_of_flat q hq i hi he A
  apply Module.Flat.rTensor_preserves_injective_linearMap f hf
  rw [h,h,e]

lemma range_exact {L : Type*} [AddCommGroup L] [Module R L]
    {f : L →ₗ[R] M} {g : M →ₗ[R] N} (h : Exact f g) :
    Exact (LinearMap.range f).subtype g := by
  intro y
  rw [h y]
  exact ⟨fun hx => ⟨⟨y,hx⟩,rfl⟩, by rintro ⟨z,rfl⟩; exact z.property⟩

lemma exact_rangeRestrict (p) : Exact (P.d (p+1)) (P.d p).rangeRestrict :=
  fun x => Iff.trans (a := (P.d p).rangeRestrict x = 0)
    ⟨congrArg Subtype.val, Subtype.ext⟩ (P.exact p x)

lemma flat_range [Module.Flat R N] (p : ℕ) : Module.Flat R (LinearMap.range (P.d p)) := by
  induction p with
  | zero =>
    exact flat_left_of_exact _ _ Subtype.val_injective P.surjective (range_exact P.exact_π)
  | succ p ih =>
    exact flat_left_of_exact _ _ Subtype.val_injective (P.d p).surjective_rangeRestrict
      (range_exact (P.exact_rangeRestrict p))

variable (M)

lemma pure_range [Module.Flat R N] (p : ℕ) :
    Injective ((LinearMap.range (P.d p)).subtype.lTensor M) := by
  cases p with
  | zero =>
    exact LinearMap.lTensor_injective_of_exact_of_flat _ P.surjective _ Subtype.val_injective
      (range_exact P.exact_π) M
  | succ p =>
    have := P.flat_range p
    exact LinearMap.lTensor_injective_of_exact_of_flat _ (P.d p).surjective_rangeRestrict _
      Subtype.val_injective (range_exact (P.exact_rangeRestrict p)) M

/-- Tensoring the unaugmented resolution with M gives zero homology
in positive resolution degrees. -/
def TorVanish : Prop :=
  ∀ p, Exact ((P.d (p+1)).rTensor M) ((P.d p).rTensor M)

lemma torVanish_flat (h : Module.Flat R N ∨ Module.Flat R M) :
    P.TorVanish M := by
  intro p
  rcases h with h|h
  · rw [LinearMap.rTensor_exact_iff_lTensor_exact]
    intro z
    change (((LinearMap.range (P.d p)).subtype.comp
      (P.d p).rangeRestrict).lTensor M) z = 0 ↔ _
    rw [LinearMap.lTensor_comp_apply, map_eq_zero_iff _ (P.pure_range M p)]
    exact lTensor_exact M (P.exact_rangeRestrict p) (P.d p).surjective_rangeRestrict z
  · exact Module.Flat.rTensor_exact M (P.exact p)

lemma exact_π_rTensor : Exact ((P.d 0).rTensor M) (P.π.rTensor M) :=
  rTensor_exact M P.exact_π P.surjective

lemma surj_π_rTensor : Surjective (P.π.rTensor M) :=
  LinearMap.rTensor_surjective M P.surjective

/-! ## Cohomological edges -/

variable (X) [X.Scalar R]

def colH (p : ℕ) (i : ℤ) :
    P.F p ⊗[R] X.H i →ₗ[R] (coeff R (P.F p) X).H i :=
  coeff.toH R _ X i

lemma col_bijective (p i) : Bijective (P.colH X p i) :=
  coeff.toH_bijective R _ X i

lemma d_colH (p : ℕ) (z : P.F (p+1) ⊗[R] X.H i) :
    ((P.tower X).d p).H i (P.colH X _ i z) =
      P.colH X p i ((P.d p).rTensor _ z) :=
  coeff.mapLeft_toH (P.d p) z

private lemma desc_aux {L : Type*} [AddCommGroup L] [Module R L]
    {q : M →ₗ[R] N} (hq : Surjective q)
    (f : M →ₗ[R] L) (h : ∀ x, q x = 0 → f x = 0) :
    ∃ g : N →ₗ[R] L, ∀ x, g (q x) = f x := by
  refine ⟨((LinearMap.ker q).liftQ f (fun x => h x)).comp
    (q.quotKerEquivOfSurjective hq).symm.toLinearMap, fun x => ?_⟩
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivOfSurjective_symm_apply]
    using (LinearMap.ker q).liftQ_apply f x

lemma exists_edge (i) :
    ∃ e : N ⊗[R] X.H i →ₗ[R] (P.total X).H i,
      ∀ z, e (P.π.rTensor _ z) = (P.tower X).ι.H i (P.colH X 0 i z) := by
  have l : (P.tower X).ι.Linear R := BackTower.linear_ι
  apply desc_aux _ (P.surj_π_rTensor _) (((P.tower X).ι.HLinear l i).comp (P.colH X 0 i))
  intro z hz
  obtain ⟨u,rfl⟩ := (P.exact_π_rTensor _ _).mp hz
  rw [LinearMap.comp_apply, ← d_colH]
  exact BackTower.ι_d_H _

def edge (i) : N ⊗[R] X.H i →ₗ[R] (P.total X).H i :=
  (P.exists_edge X i).choose

lemma edge_π (z) :
    P.edge X i (P.π.rTensor _ z) = (P.tower X).ι.H i (P.colH X 0 i z) :=
  (P.exists_edge X i).choose_spec z

lemma aug_edge (z) :
    (P.aug X).H i (P.edge X i z) = coeff.toH R N X i z := by
  obtain ⟨t,rfl⟩ := P.surj_π_rTensor _ z
  rw [edge_π, ← AddMonoidHom.comp_apply, ← Hom.comp_H, aug_ι]
  exact coeff.mapLeft_toH P.π _

lemma edge_bijective (i : ℤ) (h : ∀ j, i < j → P.TorVanish (X.H j)) :
    Bijective (P.edge X i) := by
  have he (p j) (hj : i < j) : (P.tower X).HExact p j := by
    intro y
    constructor
    · obtain ⟨t,rfl⟩ := (P.col_bijective X _ _).2 y
      rw [d_colH, map_eq_zero_iff _ (P.col_bijective X _ _).1]
      intro ht
      obtain ⟨w,rfl⟩ := (h j hj p t).mp ht
      exact ⟨_, P.d_colH X _ w⟩
    · rintro ⟨_,rfl⟩; exact BackTower.d_d_H ..
  obtain ⟨hs,hx⟩ := (P.tower X).edge_high i he
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z
    obtain ⟨t,rfl⟩ := P.surj_π_rTensor _ z
    rw [edge_π, hx _, P.exact_π_rTensor _ _]
    rintro ⟨y,hy⟩
    obtain ⟨w,rfl⟩ := (P.col_bijective X _ _).2 y
    rw [d_colH] at hy
    exact ⟨_, (P.col_bijective X _ _).1 hy⟩
  · intro c
    obtain ⟨y,rfl⟩ := hs c
    obtain ⟨t,rfl⟩ := (P.col_bijective X _ _).2 y
    exact ⟨_, P.edge_π X _⟩

variable {X} [Algebra R S] (P : Res R S)
  [Y.Scalar S] {f : X ⟶ₖ Y} (hf : f.Semilinear (algebraMap R S))

lemma compare_edge (z) :
    (P.compare hf).H i (P.edge X i z) =
      Extend.moduleMap (f.HSemilinear hf i) z := by
  rw [compare, Hom.comp_H, AddMonoidHom.comp_apply, aug_edge]
  induction z with
  | add => simp [*]
  | tmul m u =>
    obtain ⟨x,hx,rfl⟩ := cl_surj u
    rw [coeff.toH_tmul_cl _ hx, Hom.H_cl _ (coeff.cycle_mk _ hx), Hom.extend_mk,
      Extend.moduleMap_tmul, Hom.HSemilinear_apply, Hom.H_cl _ hx, cl_smul _ (hx.map _)]

lemma bijective_H_compare_iff (i) (h : ∀ j, i < j → P.TorVanish (X.H j)) :
    Bijective ((P.compare hf).H i) ↔ IsBC (algebraMap R S) (f.H i) := by
  rw [← (P.edge_bijective X i h).of_comp_iff]
  have e : (P.compare hf).H i ∘ P.edge X i =
      ⇑(Extend.moduleMap (f.HSemilinear hf i)) := funext (P.compare_edge hf)
  rw [e]
  exact Extend.bijective_iff (f.HSemilinear hf i)

end Res

variable {σ : R →+* S}

namespace Hom

variable [X.Scalar R] [Y.Scalar S] {f : X ⟶ₖ Y}

lemma RBC.isBC (h : f.RBC σ) (i : ℤ)
    (hflat : σ.Flat ∨ ∀ j, i < j → Module.Flat R (X.H j)) :
    IsBC σ (f.H i) := by
  let := σ.toAlgebra
  obtain ⟨P⟩ := (inferInstance : Nonempty (Res.{max r s} R S))
  change f.RBC (algebraMap R S) at h
  refine (P.bijective_H_compare_iff h.semi i (fun j hj =>
    P.torVanish_flat _ ?_)).mp (h.qiso P i)
  exact hflat.imp (fun h => h) (fun h => h j hj)

lemma RBC.hbc (h : f.RBC σ) (hflat : σ.Flat ∨ ∀ i, Module.Flat R (X.H i)) :
    f.HBC σ :=
  ⟨h.semi, fun i => h.isBC i (hflat.imp_right fun g j _ => g j)⟩

lemma HBC.rbc (h : f.HBC σ) (hflat : σ.Flat ∨ ∀ i, Module.Flat R (X.H i)) :
    f.RBC σ := by
  let := σ.toAlgebra
  change f.HBC (algebraMap R S) at h
  refine RBC.of_qiso h.semi (fun P i => (P.bijective_H_compare_iff h.semi i
    (fun j _ => P.torVanish_flat _ ?_)).mpr (h.isBC i))
  exact hflat.imp (fun h => h) (fun h => h j)

lemma rbc_iff_hbc (hflat : σ.Flat ∨ ∀ i, Module.Flat R (X.H i)) :
    f.RBC σ ↔ f.HBC σ :=
  ⟨(·.hbc hflat), (·.rbc hflat)⟩

lemma RBC.of_acyclic (hf : f.Semilinear σ) (hX : X.Acyclic) (hY : Y.Acyclic) :
    f.RBC σ := by
  let := σ.toAlgebra
  change f.RBC (algebraMap R S)
  refine HBC.rbc ⟨hf, fun i => ?_⟩ (.inr fun i => ?_)
  · have hx := hX i
    have hy := hY i
    exact (Extend.bijective_iff (f.HSemilinear hf i)).mp
      ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0,Subsingleton.elim ..⟩⟩
  · have hx := hX i
    infer_instance

end Hom

/-! ## Row exactness criterion -/

lemma coeff.isLE (R : Type*) [CommRing R] [X.Scalar R]
    (M : Type*) [AddCommGroup M] [Module R M] {b : ℤ} (hb : X.IsLE b) :
    (coeff R M X).IsLE b := by
  intro i hi
  have := hb i hi
  exact (inferInstance : Subsingleton (M ⊗[R] X.E i))

lemma Res.qiso_aug [X.Scalar R] (P : Res R N) {b : ℤ} (hb : X.IsLE b)
    (h : ∀ i, P.TorVanish (X.E i)) : (P.aug X).Qiso :=
  BackTower.qiso_aug _ _ (fun _ => coeff.isLE R _ hb)
    (fun i => P.surj_π_rTensor (X.E i)) (fun i => P.exact_π_rTensor (X.E i))
    (fun p i => h i p)

lemma Hom.TermBC.rbc [X.Scalar R] [Y.Scalar S] {f : X ⟶ₖ Y} (hf : f.TermBC σ)
    {b : ℤ} (hb : X.IsLE b) (hflat : ∀ i, Module.Flat R (X.E i)) :
    f.RBC σ := by
  let := σ.toAlgebra
  change f.TermBC (algebraMap R S) at hf
  refine RBC.of_qiso hf.semi (fun P => ?_)
  exact (qiso_of_bijective (extend hf.semi)
    (fun i => (extend_bijective_iff hf.semi i).mpr (hf i))).comp
    (P.qiso_aug hb (fun i => P.torVanish_flat _ (.inr (hflat i))))

/-! ## dévissage -/

namespace Res

variable (P : Res R N) [X.Scalar R] [X'.Scalar R] {a : X ⟶ₖ X'}

lemma qiso_totalMap (ha : a.Linear R) (qa : a.Qiso) : (P.totalMap ha).Qiso :=
  (P.towerMap ha).qiso_tot (fun p => coeff.qiso_mapRight (P.F p) ha qa)

lemma shortExact_totalMap [Y.Scalar R] {b : X' ⟶ₖ Y}
    (ha : a.Linear R) (hb : b.Linear R) (h : ShortExact a b) :
    ShortExact (P.totalMap ha) (P.totalMap hb) :=
  BackTower.Hom.shortExact_tot _ _ (fun p => coeff.shortExact_mapRight (P.F p) ha hb h)

end Res

namespace Hom

variable [X.Scalar R] [Y.Scalar S] [X'.Scalar R] [Y'.Scalar S]
  {f : X ⟶ₖ Y} {g : X' ⟶ₖ Y'} {a : X ⟶ₖ X'} {b : Y ⟶ₖ Y'}

lemma rbc_iff_square (hf : f.Semilinear σ) (hg : g.Semilinear σ)
    (ha : a.Linear R) (hb : b.Linear S) (qa : a.Qiso) (qb : b.Qiso)
    (sq : b.comp f = g.comp a) :
    f.RBC σ ↔ g.RBC σ := by
  let := σ.toAlgebra
  refine (rbc_iff (S := S) hf).trans (Iff.trans ?_ (rbc_iff (S := S) hg).symm)
  exact forall_congr' (fun P => qiso_iff_square (P.compare_square hf hg ha hb sq).symm
    (P.qiso_totalMap ha qa) qb)

lemma semilinear_iff_square_of_surj_inj
    (ha : a.Linear R) (hb : b.Linear S)
    (qa : ∀ i, Surjective (a.f i)) (qb : ∀ i, Injective (b.f i))
    (sq : b.comp f = g.comp a) :
    f.Semilinear σ ↔ g.Semilinear σ := by
  have h (i) (x) : b.f i (f.f i x) = g.f i (a.f i x) := Hom.congr_f sq x
  constructor
  · intro hf i r x'
    obtain ⟨x,rfl⟩ := qa i x'
    rw [← ha.map_smul, ← h, hf.map_smul, hb.map_smul, h]
  · intro hg i r x
    apply qb i
    rw [h, ha.map_smul, hg.map_smul, hb.map_smul, h]

lemma rbc_iff_bij_square
    (ha : a.Linear R) (hb : b.Linear S)
    (qa : ∀ i, Bijective (a.f i)) (qb : ∀ i, Bijective (b.f i))
    (sq : b.comp f = g.comp a) :
    f.RBC σ ↔ g.RBC σ := by
  have h := semilinear_iff_square_of_surj_inj (σ := σ) ha hb (fun i => (qa i).2)
    (fun i => (qb i).1) sq
  by_cases hf : f.Semilinear σ
  · exact rbc_iff_square hf (h.mp hf) ha hb (a.qiso_of_bijective qa) (b.qiso_of_bijective qb) sq
  · exact iff_of_false (fun H => hf H.semi) (fun H => hf (h.mpr H.semi))

end Hom

universe u v

open CategoryTheory in
lemma Hom.rbc_iff_iso_square {X X' : Cx.{u}} {Y Y' : Cx.{v}}
    [X.Scalar R] [X'.Scalar R] [Y.Scalar S] [Y'.Scalar S]
    {f : X ⟶ₖ Y} {g : X' ⟶ₖ Y'}
    (a : X ≅ X') (b : Y ≅ Y')
    (ha : a.hom.Linear R) (hb : b.hom.Linear S)
    (sq : Hom.comp b.hom f = g.comp a.hom) :
    f.RBC σ ↔ g.RBC σ :=
  rbc_iff_bij_square ha hb (iso_bijective a) (iso_bijective b) sq

namespace ShortExact

variable {Z Z' : Cx} [X.Scalar R] [Y.Scalar R] [Z.Scalar R]
  [X'.Scalar S] [Y'.Scalar S] [Z'.Scalar S]
  {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z} {f' : X' ⟶ₖ Y'} {g' : Y' ⟶ₖ Z'}
  {a : X ⟶ₖ X'} {b : Y ⟶ₖ Y'} {c : Z ⟶ₖ Z'}
  (e : ShortExact f g) (e' : ShortExact f' g')
  (hf : f.Linear R) (hg : g.Linear R) (hf' : f'.Linear S) (hg' : g'.Linear S)
  (l : f'.comp a = b.comp f) (r : g'.comp b = c.comp g)

include e e' hf hg hf' hg' l r

lemma compare_maps [Algebra R S]
    (ha : a.Semilinear (algebraMap R S)) (hb : b.Semilinear (algebraMap R S))
    (hc : c.Semilinear (algebraMap R S)) (P : Res R S) :
    (P.shortExact_totalMap hf hg e).les.Maps e'.les
      (P.compare ha).H (P.compare hb).H (P.compare hc).H :=
  maps _ _ _ _ _ (P.compare_square _ _ hf hf' l) (P.compare_square _ _ hg hg' r)

lemma left_rbc (ha : a.Semilinear σ) (hb : b.RBC σ) (hc : c.RBC σ) :
    a.RBC σ := by
  refine ⟨ha, ?_⟩
  rintro _ rfl _ P
  exact (e.compare_maps e' hf hg hf' hg' l r ha hb.semi hc.semi P).left
    (hb.qiso P) (hc.qiso P)

lemma mid_rbc (ha : a.RBC σ) (hb : b.Semilinear σ) (hc : c.RBC σ) :
    b.RBC σ := by
  refine ⟨hb, ?_⟩
  rintro _ rfl _ P
  exact (e.compare_maps e' hf hg hf' hg' l r ha.semi hb hc.semi P).mid
    (ha.qiso P) (hc.qiso P)

lemma right_rbc (ha : a.RBC σ) (hb : b.RBC σ) (hc : c.Semilinear σ) :
    c.RBC σ := by
  refine ⟨hc, ?_⟩
  rintro _ rfl _ P
  exact (e.compare_maps e' hf hg hf' hg' l r ha.semi hb.semi hc P).right
    (ha.qiso P) (hb.qiso P)

end ShortExact

namespace Hom
variable [X.Scalar R] [Y.Scalar S] {f : X ⟶ₖ Y}

open fiber in
private lemma rbc_shift_step (hf : f.Semilinear σ) :
    (f.shift (-1)).RBC σ ↔ f.RBC σ := by
  have : Fact ((id X).Linear R) := ⟨linear_id⟩
  have : Fact ((id Y).Linear S) := ⟨linear_id⟩
  have sq : (id Y).comp f = f.comp (id X) := rfl
  have h : (fiber.map f f sq).RBC σ :=
    RBC.of_acyclic (fiber.semilinear_map _ _ _ hf hf)
      (acyclic_iff.mpr qiso_id) (acyclic_iff.mpr qiso_id)
  exact ⟨fun g => (fiber.shortExact _).right_rbc (fiber.shortExact _)
      linear_ι linear_π linear_ι linear_π (map_ι _ _ sq).symm (π_map ..) g h hf,
    fun g => (fiber.shortExact _).left_rbc (fiber.shortExact _)
      linear_ι linear_π linear_ι linear_π (map_ι _ _ sq).symm (π_map ..) (hf.shift _) h g⟩

lemma rbc_shift_zero : (f.shift 0).RBC σ ↔ f.RBC σ :=
  rbc_iff_iso_square X.shiftZero Y.shiftZero linear_shiftZero_hom linear_shiftZero_hom (by ext; simp)

lemma rbc_shift_shift (h : i+j=k) :
    ((f.shift i).shift j).RBC σ ↔ (f.shift k).RBC σ :=
  rbc_iff_iso_square (X.shiftAdd h) (Y.shiftAdd h)
    (linear_shiftAdd_hom _) (linear_shiftAdd_hom _) (by ext; simp)

lemma RBC.shift (h : f.RBC σ) (i : ℤ) : (f.shift i).RBC σ := by
  induction i using Int.induction_on with
  | zero => exact rbc_shift_zero.mpr h
  | succ i ih =>
    exact (rbc_shift_step (h.semi.shift _)).mp
      ((rbc_shift_shift (show (i:ℤ)+1+ -1=i by omega)).mpr ih)
  | pred i ih =>
    exact (rbc_shift_shift (show -(i:ℤ) + -1 = -i-1 by omega)).mp
      ((rbc_shift_step ih.semi).mpr ih)

lemma rbc_shift_iff (i : ℤ) : (f.shift i).RBC σ ↔ f.RBC σ :=
  ⟨fun h => rbc_shift_zero.mp ((rbc_shift_shift (add_neg_cancel i)).mp (h.shift _)), (·.shift i)⟩

end Hom

namespace fiber
variable [X.Scalar R] [Y.Scalar R] [X'.Scalar S] [Y'.Scalar S]
  {f : X ⟶ₖ Y} {g : X' ⟶ₖ Y'} [Fact (f.Linear R)] [Fact (g.Linear S)]
  {a : X ⟶ₖ X'} {b : Y ⟶ₖ Y'}
  (sq : g.comp a = b.comp f)

lemma rbc_map (ha : a.RBC σ) (hb : b.RBC σ) : (map a b sq).RBC σ :=
  (shortExact _).mid_rbc (shortExact _) linear_ι linear_π linear_ι linear_π
    (map_ι a b sq).symm (π_map ..) (hb.shift _) (semilinear_map a b sq ha.semi hb.semi) ha

lemma rbc_source (ha : a.Semilinear σ) (hb : b.RBC σ) (hm : (map a b sq).RBC σ) :
    a.RBC σ :=
  (shortExact _).right_rbc (shortExact _) linear_ι linear_π linear_ι linear_π
    (map_ι a b sq).symm (π_map ..) (hb.shift _) hm ha

lemma rbc_target (ha : a.RBC σ) (hb : b.Semilinear σ) (hm : (map a b sq).RBC σ) :
    b.RBC σ :=
  (Hom.rbc_shift_iff _).mp ((shortExact _).left_rbc (shortExact _)
    linear_ι linear_π linear_ι linear_π
    (map_ι a b sq).symm (π_map ..) (hb.shift _) hm ha)

end fiber

namespace prod

lemma shortExact_l (X Y : Cx) : ShortExact (inl X Y) (π₂ X Y) where
  inj _ _ _ h := congrArg fst h
  surj _ y := ⟨mk 0 y,rfl⟩
  exact _ z := ⟨fun h => ⟨fst z,ext rfl h.symm⟩, by rintro ⟨_,rfl⟩; rfl⟩

lemma rbc_map [X.Scalar R] [Y.Scalar R] [X'.Scalar S] [Y'.Scalar S]
    {a : X ⟶ₖ X'} {b : Y ⟶ₖ Y'} (ha : a.RBC σ) (hb : b.RBC σ) :
    (map a b).RBC σ :=
  (shortExact_l X Y).mid_rbc (shortExact_l X' Y')
    linear_inl linear_π₂ linear_inl linear_π₂ (by ext <;> simp) rfl ha
    (semilinear_lift (ha.semi.comp linear_π₁.semi) (hb.semi.comp linear_π₂.semi)) hb

end prod

lemma Res.totalMap_comp [X.Scalar R] [X'.Scalar R] [Y.Scalar R]
    {a : X ⟶ₖ X'} {b : X' ⟶ₖ Y}
    (P : Res R N) (hb : b.Linear R) (ha : a.Linear R) :
    P.totalMap (hb.comp ha) = (P.totalMap hb).comp (P.totalMap ha) := by
  rw [totalMap,totalMap,totalMap, ← BackTower.Hom.tot_comp]
  congr 1
  exact BackTower.Hom.ext (fun _ => coeff.hom_ext (by simp))

namespace Hom

variable {f : X ⟶ₖ Y} {g : X' ⟶ₖ Y'}
  {a : X ⟶ₖ X'} {b : Y ⟶ₖ Y'} {c : X' ⟶ₖ X} {d : Y' ⟶ₖ Y}

lemma qiso_of_weak_retract
    (sq : b.comp f = g.comp a) (sq' : d.comp g = f.comp c)
    (ql : (c.comp a).Qiso) (qr : (d.comp b).Qiso)
    (h : g.Qiso) : f.Qiso := by
  intro i
  constructor
  · intro x y e
    apply (ql i).1
    rw [comp_H, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    apply congrArg
    apply (h i).1
    rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← comp_H, ← sq]
    simp [e]
  · intro y
    obtain ⟨z,rfl⟩ := (qr i).2 y
    obtain ⟨t,ht⟩ := (h i).2 (b.H i z)
    exact ⟨c.H i t, by simpa [ht] using congr_H sq'.symm t⟩

variable [X.Scalar R] [Y.Scalar S] [X'.Scalar R] [Y'.Scalar S]

lemma rbc_of_weak_retract
    (hf : f.Semilinear σ)
    (ha : a.Linear R) (hb : b.Linear S) (hc : c.Linear R) (hd : d.Linear S)
    (sq : b.comp f = g.comp a) (sq' : d.comp g = f.comp c)
    (ql : (c.comp a).Qiso) (qr : (d.comp b).Qiso)
    (h : g.RBC σ) : f.RBC σ := by
  refine ⟨hf, ?_⟩
  rintro _ rfl _ P
  refine qiso_of_weak_retract (P.compare_square hf h.semi ha hb sq)
    (P.compare_square h.semi hf hc hd sq') ?_ qr (h.qiso P)
  rw [← P.totalMap_comp]
  exact P.qiso_totalMap _ ql

end Hom
end OAI.NumberTheory.Transcendence.Cx
