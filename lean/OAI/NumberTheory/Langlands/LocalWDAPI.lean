module

public import OAI.NumberTheory.Langlands.LocalWDDefs
public import OAI.NumberTheory.Langlands.WD.Map
public import OAI.NumberTheory.Langlands.WDOps
public import OAI.NumberTheory.Langlands.WD.Morphism
public import OAI.NumberTheory.Langlands.FRep.LocalGeometric.Local
public import OAI.NumberTheory.Langlands.FRep.Unramified
public import OAI.NumberTheory.Langlands.WD.WDEulerDefs

/-!
# Properties of local WD realization

Core API class `[LocalWDTheory]` (along with data `[LocalWDData]` and `[PeriodRings]`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

private theorem exact_iff_rank
    {k V U T : Type} [Field k]
    [AddCommGroup V] [AddCommGroup U] [AddCommGroup T]
    [Module k V] [Module k U] [Module k T]
    [FiniteDimensional k U] [FiniteDimensional k T]
    (f : V →ₗ[k] U) (g : U →ₗ[k] T) :
    Function.Exact f g ↔ Module.finrank k (LinearMap.range (g.comp f)) = 0 ∧
      Module.finrank k (LinearMap.range f) = Module.finrank k (LinearMap.ker g) := by
  rw [LinearMap.exact_iff, Submodule.finrank_eq_zero, LinearMap.range_eq_bot,
    ← LinearMap.range_le_ker_iff]
  exact ⟨fun h => by rw [h]; exact ⟨le_rfl, rfl⟩,
    fun ⟨h, h'⟩ => (Submodule.eq_of_le_of_finrank_eq h h').symm⟩

open FRep LocalWeil WeilDegree
open Module Function

variable [PeriodRings] [LocalWDData]
variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (p : ℕ) [Fact p.Prime]

local notation "k" => QpBar p
local notation "GalRep" => FRep k (AbsGal K)

/-- Core API at a given local field and coefficient prime. -/
class LocalWDAt : Prop where
  /- Action on morphisms. -/
  localWDMap_id {X : GalRep} (hX : X.LocalGeometric) :
    X.localWDMap (.id X.ρ) = .id X.localWD
  localWDMap_comp {X Y Z : GalRep} (hX : X.LocalGeometric)
    (hY : Y.LocalGeometric) (hZ : Z.LocalGeometric) (g : Y.Hom Z) (f : X.Hom Y) :
    X.localWDMap (g.comp f) = (Y.localWDMap g).comp (X.localWDMap f)
  localWDMap_add {X Y : GalRep} (hX : X.LocalGeometric)
    (hY : Y.LocalGeometric) (f g : X.Hom Y) :
    X.localWDMap (f + g) = X.localWDMap f + X.localWDMap g
  localWDMap_smul {X Y : GalRep} (hX : X.LocalGeometric)
    (hY : Y.LocalGeometric) (a : k) (f : X.Hom Y) :
    X.localWDMap (a • f) = a • X.localWDMap f
  localWD_dim {X : GalRep} (hX : X.LocalGeometric) :
    X.localWD.r.dim = X.dim
  localWDMap_rank {X Y : GalRep} (hX : X.LocalGeometric)
    (hY : Y.LocalGeometric) (f : X.Hom Y) :
    finrank k (LinearMap.range (X.localWDMap f).toLinearMap) =
      finrank k (LinearMap.range f.toLinearMap)
  /- Standard operations. -/
  localWD_prod {X Y : GalRep} (hX : X.LocalGeometric) (hY : Y.LocalGeometric) :
    (X.prod Y).localWD.Iso (X.localWD.prod Y.localWD)
  localWD_pi {ι : Type} [Finite ι] {X : ι → GalRep}
    (hX : ∀ i, (X i).LocalGeometric) :
    (pi X).localWD.Iso (WD.pi fun i => (X i).localWD)
  localWD_tensor {X Y : GalRep} (hX : X.LocalGeometric) (hY : Y.LocalGeometric) :
    (X.tensor Y).localWD.Iso (X.localWD.tensor Y.localWD)
  localWD_dual {X : GalRep} (hX : X.LocalGeometric) :
    X.dual.localWD.Iso X.localWD.dual
  localWD_linHom {X Y : GalRep} (hX : X.LocalGeometric) (hY : Y.LocalGeometric) :
    (X.linHom Y).localWD.Iso (X.localWD.linHom Y.localWD)
  localWD_zero : (0 : GalRep).localWD.Iso 0
  localWD_one : (1 : GalRep).localWD.Iso 1
  localWD_tateLine (a : ℤ) :
    (tateLine K p a).localWD.Iso ((1 : WD k (LocalWeil K)).tate a)
  localWD_tate {X : GalRep} (hX : X.LocalGeometric) (a : ℤ) :
    (X.tate a).localWD.Iso (X.localWD.tate a)
  localWD_map {X : GalRep} (hX : X.LocalGeometric) (σ : Gp p) :
    (X.map σ.toAlgHom.toRingHom).localWD.Iso (X.localWD.map σ.toAlgHom.toRingHom)
  localWD_galRes' {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    {X : GalRep} (hX : X.LocalGeometric) (f : ClosureHom K L) (hf : Isometry f.base)
    (j : LocalWeil L →* LocalWeil K) (hj : Compatible j)
    (hjf : ∀ w, toGalois K (j w) = f.galMap (toGalois L w)) :
    (X.galRes f).localWD.Iso (X.localWD.comp j hj)
  /- Artin representations. -/
  localWD_of_openKer {X : GalRep} (hX : X.OpenKer) :
    X.localWD.N = 0 ∧
    X.localWD.r.Iso (X.comp (toGalois K).toMonoidHom)
  /- Residue characteristic ≠ p. -/
  localWD_char {X : GalRep} (hX : X.LocalGeometric)
    (hp : (resChar K).val ≠ p) (w : LocalWeil K) :
    X.localWD.r.char w = X.char (toGalois K w)
  localWD_roots {X : GalRep} (hX : X.LocalGeometric)
    (hp : (resChar K).val ≠ p) (w : LocalWeil K) :
    X.localWD.r.roots w = X.roots (toGalois K w)
  norm_eq_one_of_mem_localWD_roots {X : GalRep} (hX : X.LocalGeometric)
    (hp : (resChar K).val ≠ p) {w : LocalWeil K} {a : k} (ha : a ∈ X.localWD.r.roots w) :
    ‖a‖ = 1
  localWD_conj {X : GalRep} (hX : X.LocalGeometric)
    (hp : (resChar K).val ≠ p) {w : LocalWeil K} (hw : deg w ≠ 0) :
    ∃ e : X.localWD ≃ₗ[k] X, e.conj (X.localWD.r.ρ w) = X.ρ (toGalois K w)
  localWD_N_eq_zero_iff {X : GalRep} (hX : X.LocalGeometric)
    (hp : (resChar K).val ≠ p) :
    X.localWD.N = 0 ↔ (X.ρ '' (AbsGal.inertia K : Set (AbsGal K))).Finite
  localWD_of_N_eq_zero {X : GalRep} (hX : X.LocalGeometric)
    (hp : (resChar K).val ≠ p) (h : X.localWD.N = 0) :
    X.localWD.r.Iso (X.comp (toGalois K).toMonoidHom)
  localWD_unramified_iff {X : GalRep} (hX : X.LocalGeometric)
    (hp : (resChar K).val ≠ p) :
    X.localWD.Unramified ↔ X.Unramified
  localWD_eulerPart {X : GalRep} (hX : X.LocalGeometric)
    (hp : (resChar K).val ≠ p) :
    X.localWD.eulerPart.Iso
      ((X.fixed (AbsGal.inertia K)).comp (toGalois K).toMonoidHom)

/-- Properties of local WD realization. -/
class LocalWDTheory : Prop where
  toLocalWDAt (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] : LocalWDAt K p

attribute [instance 100] LocalWDTheory.toLocalWDAt

variable {K p}

namespace FRep

export LocalWDAt (localWD_zero localWD_one localWD_tateLine localWD_pi)

namespace OpenKer
export LocalWDAt (localWD_of_openKer)
end OpenKer

namespace LocalGeometric

export LocalWDAt (localWDMap_id localWDMap_comp localWDMap_add localWDMap_smul
  localWD_dim localWDMap_rank localWD_prod localWD_tensor localWD_dual localWD_linHom
  localWD_tate localWD_map localWD_galRes' localWD_char localWD_roots
  norm_eq_one_of_mem_localWD_roots localWD_conj localWD_N_eq_zero_iff localWD_of_N_eq_zero
  localWD_unramified_iff localWD_eulerPart)

variable [LocalWDAt K p]
variable {X Y Z : FRep (QpBar p) (AbsGal K)}
variable (hX : X.LocalGeometric) (hY : Y.LocalGeometric) (hZ : Z.LocalGeometric)

include hX in
theorem localWD_finrank : finrank k X.localWD = finrank k X :=
  hX.localWD_dim

include hX hY

theorem localWDMap_nullity (f : X.Hom Y) :
    finrank k (LinearMap.ker (X.localWDMap f).toLinearMap) =
      finrank k (LinearMap.ker f.toLinearMap) := by
  have h := LinearMap.finrank_range_add_finrank_ker (X.localWDMap f).toLinearMap
  rw [hX.localWD_finrank, hX.localWDMap_rank hY] at h
  exact add_left_cancel (h.trans (LinearMap.finrank_range_add_finrank_ker _).symm)

theorem localWDMap_injective (f : X.Hom Y) :
    Injective (X.localWDMap f) ↔ Injective f := by
  change Injective (X.localWDMap f).toLinearMap ↔ Injective f.toLinearMap
  simp only [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero,
    hX.localWDMap_nullity hY]

theorem localWDMap_surjective (f : X.Hom Y) :
    Surjective (X.localWDMap f) ↔ Surjective f := by
  change Surjective (X.localWDMap f).toLinearMap ↔ Surjective f.toLinearMap
  simp only [← LinearMap.range_eq_top, Submodule.eq_top_iff_finrank_eq,
    hY.localWD_finrank, hX.localWDMap_rank hY]

theorem localWDMap_bijective (f : X.Hom Y) :
    Bijective (X.localWDMap f) ↔ Bijective f :=
  and_congr (hX.localWDMap_injective hY f) (hX.localWDMap_surjective hY f)

/-- Action on intertwiners as a linear map. -/
def localWDMapLinear : X.Hom Y →ₗ[k] X.localWD.Hom Y.localWD where
  toFun := X.localWDMap
  map_add' := hX.localWDMap_add hY
  map_smul' := hX.localWDMap_smul hY

theorem localWDMap_zero : X.localWDMap (0 : X.Hom Y) = 0 :=
  map_zero (hX.localWDMapLinear hY)

theorem localWDMap_eq_zero (f : X.Hom Y) : X.localWDMap f = 0 ↔ f = 0 := by
  have h : (X.localWDMap f).toLinearMap = 0 ↔ f.toLinearMap = 0 := by
    simp only [← LinearMap.range_eq_bot, ← Submodule.finrank_eq_zero,
      hX.localWDMap_rank hY]
  exact ⟨fun e => by
      apply Representation.IntertwiningMap.ext
      exact h.mp (by rw [e]; rfl),
    fun e => e.symm ▸ hX.localWDMap_zero hY⟩

theorem injective_localWDMap :
    Injective (X.localWDMap (Y := Y)) :=
  (injective_iff_map_eq_zero (hX.localWDMapLinear hY)).mpr fun f =>
    (hX.localWDMap_eq_zero hY f).mp

theorem localWD_iso (e : X.Iso Y) : X.localWD.Iso Y.localWD := by
  obtain ⟨e⟩ := e
  let f : X.Hom Y := e.toIntertwiningMap
  exact (X.localWDMap f).iso ((hX.localWDMap_bijective hY f).mpr e.toLinearEquiv.bijective)

include hZ

theorem localWDMap_exact (f : X.Hom Y) (g : Y.Hom Z) :
    Exact (X.localWDMap f) (Y.localWDMap g) ↔ Exact f g := by
  change Exact (X.localWDMap f).toLinearMap (Y.localWDMap g).toLinearMap ↔
    Exact f.toLinearMap g.toLinearMap
  have e : (Y.localWDMap g).toLinearMap.comp (X.localWDMap f).toLinearMap =
      (X.localWDMap (g.comp f)).toLinearMap := by
    rw [hX.localWDMap_comp hY hZ]; rfl
  rw [exact_iff_rank, exact_iff_rank, e, hX.localWDMap_rank hY, hX.localWDMap_rank hZ,
    hY.localWDMap_nullity hZ]
  rfl

theorem localWDMap_shortExact (f : X.Hom Y) (g : Y.Hom Z) :
    WD.ShortExact (X.localWDMap f) (Y.localWDMap g) ↔ ShortExact f g := by
  have a := hX.localWDMap_exact hY hZ f g
  have b := hX.localWDMap_injective hY f
  have c := hY.localWDMap_surjective hZ g
  exact ⟨fun e => ⟨b.mp e.injective, c.mp e.surjective, a.mp e.exact⟩,
    fun e => ⟨b.mpr e.injective, c.mpr e.surjective, a.mpr e.exact⟩⟩

theorem localWD_SES (e : SES X Y Z) : WD.SES X.localWD Y.localWD Z.localWD := by
  obtain ⟨f, g, h⟩ := e
  exact ⟨_, _, (hX.localWDMap_shortExact hY hZ f g).mpr h⟩

end LocalGeometric
end FRep
end OAI.NumberTheory.Langlands

