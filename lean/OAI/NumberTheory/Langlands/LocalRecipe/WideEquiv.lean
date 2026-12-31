module

public import OAI.NumberTheory.Langlands.LocalRecipe.Wide
public import OAI.NumberTheory.Langlands.LocalLaw
public import OAI.NumberTheory.Langlands.ULPlan.Fun
public import OAI.NumberTheory.Langlands.EquivDefs
public import OAI.NumberTheory.Langlands.AF.Faithful.AFFullSub
public import OAI.NumberTheory.Langlands.Length.LengthBasic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalRecipe

open Filter MeasureTheory Depths
open scoped Ac Topology ENNReal

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LocalCore (C i)]
variable (R : LocalRecipe U C)

theorem wider_pass : R.plan.Pass R.wider R.plan.eval :=
  R.plan.pass_reindex (.id U) R.wider (fun _ => rfl) (fun _ => Moderate.wide)

variable [Serre.Available.{max u v}]

theorem wider_transfers : R.wider.Transfers R.mean (len R.wider.cat) :=
  R.wider.transfers_real _ (fun _ => rfl)

/-- Not changing representatives, from categorical-width limit into
evaluated-width limit. -/
def widen : AF R.cat R.wider.cat := R.plan.send _ _ R.wider_pass

theorem rep_widen (X : R.cat) : (R.widen X).rep = X.rep := rfl

theorem widen_map (X Y : R.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    R.widen.map (R.plan.map X Y f) = R.wider.map (R.widen X) (R.widen Y) f :=
  R.plan.send_eval_map id _ R.wider_pass X Y f

theorem widen_sub (X : R.cat) (s : ∀ i, Sb (X.rep i)) :
    R.widen.sub (R.plan.sub X s) = R.wider.sub (R.widen X) s :=
  R.plan.send_eval_sub id _ R.wider_pass X s

theorem len_widen (X : R.cat) : len R.wider.cat (R.widen X) = len R.cat X :=
  tendsto_nhds_unique (R.wider_transfers (R.widen X)) (R.transfers X)

/-- Every object of the evaluated-width model can be represented by a
categorical-width family. Simultaneously, stage evaluated lengths can be
taken the same (along U, almost everywhere within each stage). -/
theorem exists_narrow_map (Y : R.wider.cat) :
    ∃ X : R.cat, (∃ f, (R.wider.map (R.widen X) Y f).IsIso) ∧
      ∀ᶠ i in U.f, ∀ᵐ e ∂R.law i, R.scale i e (X.rep i) = R.scale i e (Y.rep i) := by
  obtain ⟨x,hx,⟨f,m⟩,h,l⟩ := R.trim (R.wider.ok_rep Y)
  let X := R.plan.obj x hx
  have mono : (R.wider.map (R.widen X) Y f).Monic :=
    R.wider.map_monic _ _ (Eventually.of_forall m)
  have iso : (R.wider.map (R.widen X) Y f).IsIso := by
    rw [(len_faithful _).isIso_iff, Length.rk_monic _ mono]
    refine ⟨rfl, ?_⟩
    change (elen R.wider.cat (R.widen X)).toReal = (elen R.wider.cat Y).toReal
    rw [ULPlan.elen_eq, ULPlan.elen_eq]
    exact congrArg ENNReal.toReal l
  exact ⟨X, ⟨f, iso⟩, h⟩

theorem exists_narrow (Y : R.wider.cat) :
    ∃ X : R.cat, Nonempty (IsoA (R.widen X) Y) ∧
      ∀ᶠ i in U.f, ∀ᵐ e ∂R.law i, R.scale i e (X.rep i) = R.scale i e (Y.rep i) := by
  obtain ⟨X, ⟨_, iso⟩, h⟩ := R.exists_narrow_map Y
  exact ⟨X, ⟨iso.iso⟩, h⟩

theorem widen_equiv : R.widen.IsEquiv := by
  have ff : R.widen.Faithful := R.plan.send_faithful ..
  refine ⟨ff.full_of_sub_surjective ?_, ff, ?_⟩
  · intro X t
    obtain ⟨s,rfl⟩ := R.wider.sub_surjective _ t
    exact ⟨_, R.widen_sub X s⟩
  · intro Y
    obtain ⟨X,h,_⟩ := R.exists_narrow Y
    exact ⟨X,h⟩

/-- Joint limit law for evaluated-width representatives; on the RHS,
use *any* corresponding categorical-width objects. As in Joint both
integrands are continuous on compact spaces with finite measures. -/
theorem wider_joint [LocalLimitsKit.{u,v}] (n : ℕ) (Y : Fin n → R.wider.cat)
    (X : Fin n → R.cat) (h : ∀ k, IsoA (R.widen (X k)) (Y k))
    (f : (Fin n → ℝ) → ℝ) (hf : Continuous f) :
    Tendsto (fun i => ∫ e, f (fun k => R.scale i e ((Y k).rep i)) ∂R.law i) U.f
      (𝓝 (∫ e, f (fun k => evlen e (X k)) ∂evalLaw R.cat)) := by
  choose Z g p using fun k => R.exists_narrow (Y k)
  have w (e) (k) : evlen e (X k) = evlen e (Z k) := by
    obtain ⟨i⟩ := g k
    let j := (h k).trans i.symm
    obtain ⟨m, hm⟩ := R.widen_equiv.full j.hom
    have u : m.IsIso := by
      apply R.widen_equiv.faithful.of_map_isIso
      rw [hm]
      exact j.hom_isIso
    exact Length.iso _ u.iso
  simp only [w]
  refine (R.joint n Z f hf).congr' ?_
  filter_upwards [eventually_all.mpr p] with i hi
  exact integral_congr_ae ((eventually_all.mpr hi).mono (fun _ he => congrArg f (funext he)))

end OAI.NumberTheory.Langlands.LocalRecipe
