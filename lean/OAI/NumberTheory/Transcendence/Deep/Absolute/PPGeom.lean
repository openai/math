module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.ArMove
public import OAI.NumberTheory.Transcendence.Deep.Absolute.ArPM
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPTrunc
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Scalar

/-! Arithmetic and generic diagrams for p-adic period comparison. -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Period

open Arith.Local

variable (p : ℕ) [Fact p.Prime]

abbrev O := (integers (Qpbar p) : Type)
abbrev W := (integers (unram p) : Type)

abbrev incl : O p →+* Qpbar p := (integers (Qpbar p)).subtype

abbrev arith : SchFT (Qpbar p) ⥤ PairScheme := arSpace (incl p)

abbrev gen : SchFT (Qpbar p) ⥤ PairScheme := arSpace (.id (Qpbar p))

abbrev specialize : gen p ⟶ arith p := arSpace.generic (incl p)

abbrev baseO : ValBase (arith p) (O p) := arSpace.taut (incl p)

abbrev baseZ : ValBase (arith p) ℤ_[p] := arSpace.valBase (incl p) (algebraMap _ _)

abbrev baseW : ValBase (arith p) (W p) := arSpace.valBase (incl p) (algebraMap _ _)

abbrev baseK : ValBase (gen p) (Qpbar p) := arSpace.valBase (.id _) (.id _)

lemma baseO_pre_Z : (baseO p).pre (algebraMap ℤ_[p] _) = baseZ p :=
  arSpace.taut_pre ..

lemma baseO_pre_W : (baseO p).pre (algebraMap (W p) _) = baseW p :=
  arSpace.taut_pre ..

lemma baseW_pre_Z : (baseW p).pre (algebraMap ℤ_[p] _) = baseZ p := by
  rw [← baseO_pre_W, ← ValBase.pre_comp, ← IsScalarTower.algebraMap_eq,
    baseO_pre_Z]

lemma baseO_specialize : (baseO p).pull (specialize p) = (baseK p).pre (incl p) :=
  ValBase.ext fun _ => by
    change Sp.map (incl p) ≫ 𝟙 _ = Sp.map (RingHom.id _) ≫ _
    rw [Sp.map_id, Category.comp_id, Category.id_comp]
    rfl

lemma baseZ_specialize :
    (baseZ p).pull (specialize p) = (baseK p).pre (algebraMap ℤ_[p] _) := by
  rw [← baseO_pre_Z, ValBase.pre_pull, baseO_specialize, ← ValBase.pre_comp]
  exact congrArg _ (IsScalarTower.algebraMap_eq _ (O p) _).symm

lemma baseW_specialize :
    (baseW p).pull (specialize p) = (baseK p).pre (algebraMap (W p) _) := by
  rw [← baseO_pre_W, ValBase.pre_pull, baseO_specialize, ← ValBase.pre_comp]
  exact congrArg _ (IsScalarTower.algebraMap_eq _ (O p) _).symm

variable {p}

abbrev bc (g : GQp p) :=
  SFT.baseChangeFunctor (Sp.map g.toRingHom)

abbrev twist (g : GQp p) : bc g ⋙ arith p ⟶ arith p :=
  arSpace.baseChange g.toRingHom (PP.onInt g) rfl

abbrev twistK (g : GQp p) : bc g ⋙ gen p ⟶ gen p :=
  arSpace.baseChange g.toRingHom g.toRingHom rfl

lemma specialize_twist (g : GQp p) :
    Functor.whiskerLeft (bc g) (specialize p) ≫ twist g =
      twistK g ≫ specialize p :=
  NatTrans.ext (funext fun _ => arSpace.generic_baseChange _ _ _ _)

lemma baseO_twist (g : GQp p) :
    (baseO p).pull (twist g) = ((baseO p).reindex (bc g)).pre (PP.onInt g) :=
  ValBase.ext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm

lemma baseK_twist (g : GQp p) :
    (baseK p).pull (twistK g) = ((baseK p).reindex (bc g)).pre g.toRingHom :=
  ValBase.ext fun _ => by
    change Sp.map g.toRingHom ≫ Sp.map (RingHom.id _) = Sp.map (RingHom.id _) ≫ _
    rw [Sp.map_id, Category.comp_id, Category.id_comp]
    rfl


lemma onInt_z (g : GQp p) :
    (PP.onInt g).comp (algebraMap ℤ_[p] _) = algebraMap _ _ := by
  apply RingHom.ext
  intro x
  apply Subtype.ext
  change g ((algebraMap ℤ_[p] (O p) x) : Qpbar p) = _
  rw [coe_algebraMap_zp_integers]
  exact (g.commutes (x : ℚ_[p]))

lemma baseZ_twist (g : GQp p) :
    (baseZ p).pull (twist g) = (baseZ p).reindex (bc g) := by
  rw [← baseO_pre_Z, ValBase.pre_pull, baseO_twist, ← ValBase.pre_comp, onInt_z]
  rfl

lemma denoms (b : Qpbar p) :
    ∃ (m : ℕ) (a : O p), b * p ^ m = incl p a := by
  have : Filter.Tendsto (fun m : ℕ => b * p ^ m) .atTop (nhds (b * (0 : Qpbar p))) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_p_lt_one p _)).const_mul b
  rw [mul_zero] at this
  obtain ⟨m, hm⟩ := (this.eventually ((isOpen_integers _).mem_nhds (integers _).zero_mem)).exists
  exact ⟨m, ⟨_, hm⟩, rfl⟩

end OAI.NumberTheory.Transcendence.Deep.Period
