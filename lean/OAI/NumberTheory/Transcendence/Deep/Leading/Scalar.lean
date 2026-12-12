module

public import OAI.NumberTheory.Transcendence.Deep.Leading.Reduction
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPSpec
import OAI.NumberTheory.Transcendence.Deep.Fontaine.Invariants
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtGmProof

/-!
# Scalars

* The comparison induces a character on base fields by its value
  at a point.
* Nonvanishing on the Tate object shows this character is nonzero.
* Galois compatibility determines the character uniquely.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Deep.Leading
open Cell hiding X
open Arith.Local

variable {p : ℕ} [Fact p.Prime]

local notation "k" => Qpbar p
local notation "pt" => Sp.pt (place p)
local notation "R" => BDPlus p

local notation "𝟏" => 𝟙_ (Cell (SchFT (Qpbar p)))

variable (pp : PP) (e : Cyclo p (integers ℂ_[p]))
variable {X Y : Cell (SchFT (Qpbar p))} {i j n : ℤ}

lemma t_ne : (BPos.t e : R) ≠ 0 :=
  fun h => BD.t_ne e (by rw [← BD.inc_t,h,map_zero])

variable [ArtinKit]

lemma pp_tate_lead [pp.Weak] :
    ∃ y, pp p _ _ (Gm.dlogD k) = (BPos.t e : R) • y ∧ spec _ _ y ≠ 0 := by
  let ι : qbar →+* k := (IsAlgClosed.lift («R» := ℚ)).toRingHom
  have hn : Gm.kummerQ ι p ≠ 0 := by
    let s := Sp.pt (pEmbedAlg p ι)
    rw [← Gm.BET_eq_kummerQ ι p s
      (fun x => by dsimp [s]; rw [Sp.toRingHom_pt,pEmbedAlg_ι])]
    exact ((Gm.hbBasis s ℚ).formsBasis.map_bc ((single (Gm k)).isBaseChange_BET s p 1).isBC
      ).linearIndependent.ne_zero ()
  obtain ⟨u,hu⟩ : Associated (BPos.t e : R) (BPos.t (tateCycloCp p ι)) :=
    associated_of_dvd_dvd
      (BD.param_dvd (BD.t_parameter _) (BD.t_parameter _))
      (BD.param_dvd (BD.t_parameter _) (BD.t_parameter _))
  refine ⟨(-(u:R)) • (1 ⊗ₜ[ℚ_[p]] Gm.kummerQ ι p), ?_, ?_⟩
  · rw [pp.tate ι, smul_smul, mul_neg, hu, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl
  · rw [map_smulₛₗ, map_neg]
    exact smul_ne_zero (neg_ne_zero.mpr ((u.isUnit.map _).ne_zero)) (spec_et_ne hn)

variable (p) in
def fiberOne : Fib 𝟏 0 := originate _ _ (unitB pt ℚ 1)

variable (p) in
lemma spec_one : spec _ _ (fiberOne p) = unitB pt ℂ 1 := by
  rw [fiberOne, spec_orig, ← toBC_oneC (place p), oneC, toBC_tmul, one_smul]

lemma multiple_one (x : Fib 𝟏 0) : ∃ a : R, x = a • fiberOne p := by
  induction x using (orig_bc 𝟏 0).induction with
  | add _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨_, (add_smul a b _).symm⟩
  | smul a x =>
    obtain ⟨b,rfl⟩ := (unitB pt ℚ).surjective x
    refine ⟨a * algebraMap ℚ R b, ?_⟩
    rw [mul_smul,fiberOne,← (orig_bc 𝟏 0).map_smul, ← map_smul, smul_eq_mul,mul_one]

lemma pair_one (x : Fib X i) :
    Fib.pair (zero_add i) (fiberOne p) x = Fib.pull i (λ_ X).hom x := by
  induction x using (orig_bc X i).induction with
  | add => simp [*]
  | smul a x =>
    rw [map_smul,map_smul,orig_pull,fiberOne,orig_pair,unitB_oneS,crossB,crossS_one_left]

lemma Fib.pull_injective (f : X ≅ Y) : Function.Injective (Fib.pull i f.hom) := by
  apply Function.LeftInverse.injective (g := Fib.pull i f.inv)
  intro x
  induction x using (orig_bc Y i).induction with
  | add => simp [*]
  | smul a x =>
    rw [map_smul,map_smul,orig_pull,orig_pull]
    unfold pullB
    rw [← LinearMap.comp_apply, ← pullS_comp, f.inv_hom_id, pullS_id]
    rfl

lemma et_one : (1 : R) ⊗ₜ[ℚ_[p]] oneETX (SFT.forget _) p = fiberOne p := by
  apply (Fib.pull_injective (λ_ 𝟏))
  rw [← pair_one]
  set x := (1 : R) ⊗ₜ[ℚ_[p]] (oneETX (SFT.forget _) p : (𝟏).ET p 0)
  have h : Fib.pair (zero_add 0) (fiberOne p) x = Fib.pair (zero_add 0) x (fiberOne p) := by
    obtain ⟨a,e⟩ := multiple_one x
    rw [e,map_smul,map_smul,LinearMap.smul_apply]
  rw [h, fiberOne, originate, Fib.pull, LinearMap.baseChange_tmul, Fib.pair]
  unfold x
  rw [tensorPair_tmul, one_mul]
  congr 1
  exact oneETX_cross ..

/-- Linearity and unit preservation by the weak comparison. -/
theorem scalar_one [pp.Weak] :
    (∀ {X : Cell (SchFT k)} {i} (a : k) (x : X.HD i),
      pp p X i (a • x) = a • pp p X i x) ∧ pp p 𝟏 0 (unitD k 1) = fiberOne p := by
  choose μ hμ using fun a => multiple_one (pp p 𝟏 0 (unitD k a))
  have sm {X : Cell (SchFT k)} {i} (a : k) (x : X.HD i) :
      pp p X i (a • x) = μ a • pp p X i x := by
    apply Fib.pull_injective (λ_ X)
    rw [map_smul, ← pair_one (pp p _ _ x), ← LinearMap.smul_apply, ← map_smul, ← hμ]
    rw [Fib.pair, Fib.pull, ← pp.cross, ← pp.pull]
    rw [map_smul, ← crossD_one_left, ← LinearMap.smul_apply, ← map_smul,
      ← map_smul, smul_eq_mul, mul_one]
  have hn : fiberOne p ≠ 0 := fun hz => (one_ne_zero (α := ℂ)) <|
    (unitB pt ℂ).injective (by rw [← spec_one,hz,map_zero,map_zero])
  have inj {a b : R} : a • fiberOne p = b • fiberOne p → a = b := fun h => smul_left_injective R hn h
  have one : μ 1 = 1 := by
    have ht : pp p _ _ (Gm.dlogD k) ≠ 0 := by
      obtain ⟨y,h,h'⟩ := pp_tate_lead pp (FontaineBase.root p (integers ℂ_[p]))
      rw [h]
      exact smul_ne_zero (t_ne _) fun hz => h' (by rw [hz,map_zero])
    apply smul_left_injective R ht
    beta_reduce
    rw [← sm,one_smul,one_smul]
  let f : k →+* R :=
    { toFun := μ
      map_add' := fun a b => inj (by rw [add_smul, ← hμ, ← hμ, ← hμ, map_add, pp.add])
      map_zero' := inj (by rw [zero_smul, ← hμ, map_zero, pp.zero])
      map_one' := one
      map_mul' := fun a b => inj (by
        rw [mul_smul, ← hμ, ← hμ, ← sm, ← map_smul, smul_eq_mul]) }
  have pu : pp p 𝟏 0 (unitD k 1) = fiberOne p := by rw [hμ,one,one_smul]
  have gal (g : GQp p) (a : k) : BDPlus.act g (μ a) = μ (g a) := by
    let u := Sp.map g.toRingHom
    have hu : u ≫ 𝟙 _ = 𝟙 _ ≫ u := by simp
    let c : Along 𝟏 𝟏 u := Along.single u u hu
    have hc (b : k) : c.pullD 0 (unitD k b) = unitD k (g b) :=
      Along.pullD_constD (X := SFT.base (Sp k)) (Y := SFT.base (Sp k)) g.toRingHom u hu b
    apply inj
    symm
    rw [← hμ, ← hc, pp.along g c, hμ, map_smul, tensorCoeff_smul, ← pu,
      ← pp.along g c, hc, map_one]
    rfl
  refine ⟨fun {X i} a x => ?_, pu⟩
  have he : μ a = algebraMap k R a := BDPlus.unique_alg f gal a
  rw [sm, he, IsScalarTower.algebraMap_smul]

theorem scalar [pp.Weak] : pp.Scalar where
  smul a x := (scalar_one pp).1 a x

end OAI.NumberTheory.Transcendence.Deep.Leading
