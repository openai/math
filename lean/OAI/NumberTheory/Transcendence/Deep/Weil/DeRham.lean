module

public import OAI.NumberTheory.Transcendence.Deep.Weil.DeRhamSpec
public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps
import OAI.NumberTheory.Transcendence.Geo.Betti.ZigCup

/-!
# Local purity via de Rham comparison

Transfer the extension to Betti.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.Deep.Weil

open Geo Analytic Betti

lemma augment_cup (A : DiffSpace) (s : A.Scalar ℂ) :
    (CxSh.Pairing.const A.site (Cx.single.mul ℂ)).rg.Maps
      (dCup A) s.augment s.augment s.augment :=
  s.constMap.single_cup.rg

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
attribute [local instance] Cx.ScalarF.comp'
attribute [local implicit_reducible] SFT.baseChangeFunctor

local notation "σ" => RingHom.id ℂ

def hpair (X : SchFT ℂ) :
    ((Hol σ).obj (op X)).Pairing ((Hol σ).obj (op X)) ((Hol σ).obj (op X)) :=
  dCup ((holSpaces σ).obj X)

lemma NtoHol_cup (X : SchFT ℂ) :
    let u := (NtoHol σ).app (op X)
    (opair X).Maps (hpair X) u u u :=
  dCup_map ((compareSpaces σ).app X)

lemma toHol_cup (X : SchFT ℂ) :
    let u := (toHol σ).app (op X)
    (sheafPair (X.pt stdC) (AddMonoidHom.mul : ℂ →+ ℂ →+ ℂ)).Maps (hpair X) u u u :=
  augment_cup _ ((holScalars σ).app X)

attribute [local irreducible]
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar
  compareMap toHol Nunit
  Cell.coh Cell.cohNat Cx.Hom.H Cell.betSh

open Cell

def coSingle (X : SchFT ℂ) (i : ℤ) :
    ((single X).coh (N ℂ)).H i ≃ₗ[ℂ] CO X i :=
  ofCxIso ℂ i (cohSingleIso _ _) (cohSingleIso_linear _ _ _)

variable [Geo.Comparison]

section
variable {X Y : SchFT ℂ} [Smooth X.π] [Smooth Y.π]

/-- The comparison between the two realizations. -/
def toBet (X : SchFT ℂ) [Smooth X.π] (i : ℤ) :
    CO X i ≃ₗ[ℂ] (single X).HB stdC ℂ i :=
  (coSingle X i).symm.trans ((LinearEquiv.ofBijective _
    ((single X).fromN_bijective σ (fun _ => ‹Smooth X.π›) i)).trans
    (LinearEquiv.ofBijective _
       ((IsBC.iff_bijective_id _).mp ((single X).isBC_period σ i))))

lemma toBet_single (i) (x) :
    toBet X i (coSingle X i x) = (single X).period σ i ((single X).fromN i x) := by
  rw [toBet, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply]
  rfl

lemma toBet_pullO (f : X ⟶ Y) (i) (x) :
    toBet X i (pullO f i x) = pullB stdC ℂ i (singleMap f) (toBet Y i x) := by
  obtain ⟨x, rfl⟩ := (coSingle Y i).surjective x
  rw [toBet_single, ← period_pullD, pullD_fromN, ← toBet_single]
  congr 1
  exact (Cx.square_H_apply (cohSingleIso_naturality (N ℂ) f) x).symm

lemma toBet_eq {i} (x) {y z}
    (hz : ClassZig (singleB stdC ℂ i X y) z) :
    toBet X i x = y ↔
      ((NtoHol σ).app (op X)).H i x = ((toHol σ).app (op X)).H i z := by
  obtain ⟨x, rfl⟩ := (coSingle X i).surjective x
  rw [toBet_single]
  exact single_period_fromN_eq_iff σ i X x hz

omit [Smooth X.π] in
lemma exists_classZig {i} (y : (single X).HB stdC ℂ i) :
    ∃ z, ClassZig (singleB stdC ℂ i X y) z := by
  obtain ⟨z,h⟩ := (ZigComparison.zag X stdC ℂ i).surjective
    (((Betti.toMiddle ℂ).app _).H i (singleB stdC ℂ i X y))
  exact ⟨z,h.symm⟩

lemma toBet_cupO {i j k : ℤ} (h : i+j=k) (x y) :
    toBet X k (cupO h x y) = cupSingle h (toBet X i x) (toBet X j y) := by
  obtain ⟨z,hz⟩ := exists_classZig (toBet X i x)
  obtain ⟨w,hw⟩ := exists_classZig (toBet X j y)
  rw [toBet_eq _ (by
    rw [cupSingle, LinearEquiv.apply_symm_apply, cupH_apply]
    exact hz.cup hw AddMonoidHom.mul h)]
  rw [cupO_apply, (NtoHol_cup X).H, (toBet_eq x hz).mp rfl, (toBet_eq y hw).mp rfl]
  exact ((toHol_cup X).H h z w).symm

end

namespace CExtension

variable {S : Setting} {τ : S.O →+* ℂ} (E : CExtension τ)
  {X Y : SchFT S.O} [Smooth X.π] [Smooth Y.π] [IsProjective X.π] [IsProjective Y.π]

local instance fiber_smooth : Smooth (fiber τ X).π :=
  MorphismProperty.of_isPullback (X.cart _).pb inferInstance

def spBet (f : special X ⟶ special Y) (i : ℤ) :
    HBC τ Y i →ₗ[ℂ] HBC τ X i :=
  toBet (fiber τ X) i ∘ₗ E.sp f i ∘ₗ (toBet (fiber τ Y) i).symm

lemma spBet_toBet (f : special X ⟶ special Y) (i) (x) :
    E.spBet f i (toBet (fiber τ Y) i x) = toBet (fiber τ X) i (E.sp f i x) := by
  simp only [spBet,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]

def bet : Extension τ where
  sp := E.spBet
  sp_red f i := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := (toBet _ i).surjective x
    rw [spBet_toBet, E.sp_red]
    exact toBet_pullO _ i x
  sp_comp f g i := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := (toBet _ i).surjective x
    rw [spBet_toBet, LinearMap.comp_apply, spBet_toBet, spBet_toBet, E.sp_comp,
        LinearMap.comp_apply]
  sp_cup {_ _} _ _ _ _ f {_ _ _} h x y := by
    obtain ⟨x, rfl⟩ := (toBet _ _).surjective x
    obtain ⟨y, rfl⟩ := (toBet _ _).surjective y
    rw [← toBet_cupO, spBet_toBet, spBet_toBet, spBet_toBet, E.sp_cup, toBet_cupO]

lemma bet_injective (f : special X ⟶ special Y) (i)
    (h : Function.Injective (E.sp f i)) :
    Function.Injective (E.bet.sp f i) :=
  (toBet _ i).injective.comp (h.comp (toBet _ i).symm.injective)

lemma bet_charpoly (f : special X ⟶ special X) (i)
    [Module.Finite ℂ (CC τ X i)] [Module.Finite ℂ (HBC τ X i)] :
    (E.bet.sp f i).charpoly = (E.sp f i).charpoly :=
  (toBet _ i).charpoly_conj (E.sp f i)

end CExtension

public theorem CPurity.assemblyStep [LocalPurity] : CPurity where
  roots {S τ} E {X} _ _ {f} _ hn hf h0 i _ := by
    have : Module.Finite ℂ (HBC τ X i) := HBFinite.finite ..
    rw [← E.bet_charpoly]
    exact LocalPurity.roots E.bet hn hf (E.bet_injective f _ h0) i

end OAI.NumberTheory.Transcendence.Deep.Weil
