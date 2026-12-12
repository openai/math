module

public import OAI.NumberTheory.Transcendence.Arith.CFT.Spec
public import OAI.NumberTheory.Transcendence.Arith.Cyclo.Character
public import OAI.NumberTheory.Transcendence.Torsion.ZHat

/-! # Idèle character modulo m -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open NumberField

variable {K : Type*} [Field K] [NumberField K]

namespace Idele

def cycloHat : Idele K →* ZHat where
  toFun x p := cyclo p.val x
  map_one' := by funext; simp
  map_mul' x y := by funext; simp

@[simp] lemma cycloHat_apply (x : Idele K) (p : Nat.Primes) :
    cycloHat x p = cyclo p.val x := rfl

lemma continuous_cycloHat : Continuous (cycloHat (K := K)) :=
  continuous_pi fun p => Units.continuous_val.comp (continuous_cyclo p.val)

variable (m : ℕ) [NeZero m]

def cycloMod : Idele K →* (ZMod m)ˣ :=
  ((ZHat.mod m).toMonoidHom.comp cycloHat).toHomUnits

lemma continuous_cycloMod : Continuous (cycloMod m (K := K)) :=
  Units.continuous_iff.mpr ⟨(ZHat.continuous_mod m).comp continuous_cycloHat,
    ((ZHat.continuous_mod m).comp continuous_cycloHat).comp continuous_inv⟩

@[simp] lemma cycloMod_diag (x : Kˣ) : cycloMod m (diag x) = 1 := by
  apply Units.ext
  have : cycloHat (diag x) = 1 := by funext; simp
  change ZHat.mod m (cycloHat _) = _
  rw [this, map_one]
  rfl

lemma cycloMod_inf_neg_one {v : InfinitePlace K} (hv : v.IsReal) :
    cycloMod m (single (.inf v) (-1)) = -1 := by
  have : cycloHat (single (.inf v) (-1)) = -1 := by funext; simp [cyclo_inf_neg_one _ hv]
  apply Units.ext
  change ZHat.mod m (cycloHat _) = _
  rw [this, map_neg, map_one]
  rfl

lemma cycloMod_away {v : FinPlace K} (hv : ¬ v.resPrime.val ∣ m)
    {x : v.place.Completionˣ} (hx : v.ord x = 1) :
    (cycloMod m (single _ x) : ZMod m) = v.asIdeal.absNorm := by
  change ZHat.mod m (cycloHat _) = _
  rw [← map_natCast (ZHat.mod m), ZHat.mod_eq, ZHat.dvd_iff]
  intro p
  simp only [Pi.sub_apply, Pi.natCast_apply, cycloHat_apply]
  by_cases h : v.resPrime.val = p.val
  · apply IsUnit.dvd
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact p.property.coprime_iff_not_dvd.mpr (h ▸ hv)
  · have e : (cyclo p.val (single _ x) : ℤ_[p.val]) = v.asIdeal.absNorm := by
      apply Subtype.ext
      rw [cyclo_away h, hx, zpow_one, PadicInt.coe_natCast]
    rw [e, sub_self]
    exact dvd_zero _

end Idele

namespace CFT

variable (K) in
/-- Hecke character via cyclotomy mod `m`. -/
def cycloHecke {m : ℕ} [NeZero m] (φ : (ZMod m)ˣ →* qbar) : Hecke K where
  toMonoidHom := φ.comp (Idele.cycloMod m)
  isOpen_ker := (isOpen_discrete {x | φ x = 1}).preimage (Idele.continuous_cycloMod m)
  principal x := by change φ (Idele.cycloMod m _) = 1; simp

lemma cycloHecke_apply {m : ℕ} [NeZero m] (φ : (ZMod m)ˣ →* qbar) (x : Idele K) :
    cycloHecke K φ x = φ (Idele.cycloMod m x) := rfl

theorem CycloAux.assemblyStep : CycloAux where
  exists_cyclo K _ m _ φ := by
    refine ⟨cycloHecke K φ, ?_, ?_⟩
    · intro v hv x hx z hz
      have h : Idele.cycloMod m (Idele.single _ x) = z :=
        Units.ext ((Idele.cycloMod_away m hv hx).trans hz.symm)
      rw [Hecke.component_apply, cycloHecke_apply, h]
    · intro v hv
      rw [Hecke.parity, Hecke.component_apply, cycloHecke_apply, Idele.cycloMod_inf_neg_one m hv]

end CFT

end OAI.NumberTheory.Transcendence.Arith
