module

public import OAI.NumberTheory.Transcendence.Arith.MaxUnramified
public import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc
public import OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.FirstCohomology

/-!
# Tate actions

Indices are integers. Positive 1 means the cyclotomic action.
Coordinates via a choice of roots (irrelevant for the action). The
representation on ℚp, and more generally on any topological ℤp-module.
Also sets up standard localization maps for Galois cohomology.
-/

@[expose] public noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate

open Arith Arith.Local

variable (p : ℕ) [Fact p.Prime]

section
variable (n : ℤ) (M : Type*) [AddCommGroup M] [Module ℤ_[p] M]
    [TopologicalSpace M] [ContinuousSMul ℤ_[p] M]

def tateWith : Action GQ M where
  act g := DistribSMul.toAddMonoidHom _ (cycQ p g ^ n).val
  one := by simp
  mul := by simp [mul_zpow, mul_smul]
  cont := by
    change Continuous (fun x : GQ × M => (cycQ p x.1 ^ n).val • x.2)
    exact (Units.continuous_val.comp (((continuous_cycQ p).comp continuous_fst).zpow n)).smul
      continuous_snd

instance {R : Type*} [Semiring R] [Module R M] [SMulCommClass ℤ_[p] R M] :
    (tateWith p n M).Linear R :=
  ⟨fun _ _ _ => smul_comm _ _ _⟩
end

abbrev tate (n : ℤ) : Action GQ ℚ_[p] := tateWith p n ℚ_[p]

def tateLoc (n : ℤ) : Action (GQp p) ℚ_[p] :=
  let ι : qbar →+* Qpbar p := Classical.ofNonempty
  (tate p n).comp (resQ ι) (continuous_resQ ι)

lemma tate_apply (n : ℤ) (g : GQ) (x : ℚ_[p]) :
    (tate p n) g x = ↑(cycQ p g ^ n).val * x := rfl

lemma tateLoc_apply (n : ℤ) (g : GQp p) (x : ℚ_[p]) :
    (tateLoc p n) g x = ↑(cyc p g ^ n).val * x := by
  simp [tateLoc, tate_apply, cycQ_resQ]

instance (n : ℤ) : (tateLoc p n).Linear ℚ_[p] := by unfold tateLoc; infer_instance

variable {p}

lemma tateLoc_eq_comp_tate (ι : qbar →+* Qpbar p) (n : ℤ) :
    tateLoc p n = (tate p n).comp (resQ ι) (continuous_resQ ι) := by
  ext g x; simp [tateLoc_apply, tate_apply, cycQ_resQ]

/-! ## Restricting between two given actions -/

section
variable {G H M : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  (ρ : Action G M) (σ : Action H M)
  (f : H →* G) (hf : Continuous f) (h : ∀ g x, σ g x = ρ (f g) x)

include hf h

def Z1.pull : Z1 ρ →+ Z1 σ where
  toFun x := ⟨_, x.cont.comp hf, by simp [x.mul, h]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma Z1.pull_apply (x : Z1 ρ) (g : H) :
    (Z1.pull ρ σ f hf h x) g = x (f g) := rfl

@[simp] lemma Z1.pull_d (x : M) :
    Z1.pull ρ σ f hf h (ρ.d x) = σ.d x := by
  ext g; simp [h]

def H1.pull : H1 ρ →+ H1 σ :=
  H1.lift ((H1.mk σ).comp (Z1.pull ρ σ f hf h)) (by simp)

@[simp] lemma H1.pull_cls (x : Z1 ρ) :
    H1.pull ρ σ f hf h x.cls = (Z1.pull ρ σ f hf h x).cls := rfl

variable (R : Type*) [Semiring R] [Module R M] [ContinuousConstSMul R M]
  [ρ.Linear R] [σ.Linear R]

def H1.pullL : H1 ρ →ₗ[R] H1 σ where
  __ := H1.pull ρ σ f hf h
  map_smul' r x := by induction x using H1.induction; rfl

@[simp] lemma H1.pullL_apply (x : H1 ρ) :
    H1.pullL ρ σ f hf h R x = H1.pull ρ σ f hf h x := rfl

end

section
variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [TopologicalSpace M]
  (ρ : Action G M) (U : Subgroup G) [U.Normal]
  (h : ∀ g ∈ U, ∀ x, ρ g x = x)

instance {R : Type*} [Semiring R] [Module R M] [ρ.Linear R] :
    (ρ.res U).Linear R :=
  ⟨fun g => ρ.map_smul g.val⟩

def Action.descend : Action (G ⧸ U) M where
  act := QuotientGroup.lift U (ρ.repr ℤ) (by
      intro g hg
      exact LinearMap.ext (h g hg))
    |> fun f y => (f y).toAddMonoidHom
  one x := ρ.one x
  mul g k x := QuotientGroup.induction_on g fun g =>
    QuotientGroup.induction_on k fun k => ρ.mul g k x
  cont := by
    let q : G → G ⧸ U := QuotientGroup.mk
    have op : IsOpenMap q := QuotientGroup.isOpenMap_coe
    have hc : Continuous q := QuotientGroup.continuous_mk
    have hs : Surjective q := QuotientGroup.mk_surjective
    exact (((op.prodMap (IsOpenMap.id (X := M))).isQuotientMap
      (hc.prodMap continuous_id) (hs.prodMap surjective_id)).continuous_iff.mpr ρ.cont)

@[simp] lemma Action.descend_mk (g : G) :
    ρ.descend U h (g : G ⧸ U) = ρ g := rfl

instance {R : Type*} [Semiring R] [Module R M] [ρ.Linear R] :
    (ρ.descend U h).Linear R :=
  ⟨fun g => QuotientGroup.induction_on g fun g => ρ.map_smul g⟩

end

/-- Primes above p; S omits archimedean places (always allowed). -/
def pSet (K : IntermediateField ℚ ℂ) [NumberField K] (p : ℕ) :
    Set (FinPlace K) := {v | v.resPrime.val = p}

section
variable (K : IntermediateField ℚ ℂ) [NumberField K] (p : ℕ) [Fact p.Prime]
  (n : ℤ) (M : Type*) [AddCommGroup M] [Module ℤ_[p] M]
  [TopologicalSpace M] [ContinuousSMul ℤ_[p] M]
  (S : Set (FinPlace K)) (hS : pSet K p ⊆ S)

include hS in
theorem cycQ_ramKernel :
    ∀ g ∈ ramKernel S, cycQ p g = 1 := by
  let f := (cycQ p).comp (GK K).subtype
  change ramKernel S ≤ f.ker
  apply ramKernel_le
  · exact isClosed_eq ((continuous_cycQ p).comp continuous_subtype_val) continuous_const
  · intro ℓ hℓ ι hv
    have hn : ℓ ≠ p := fun he => hv (hS ((resPrime_finPlace _ _).trans he))
    rintro g ⟨a, ha, rfl⟩
    exact cycQ_inertia _ ha hn

def tateWithS (hS : pSet K p ⊆ S) : Action (GKS S) M :=
  ((tateWith p n M).res _).descend _ <| by
    intro g hg x
    change (cycQ p g ^ n).val • x = x
    simp [cycQ_ramKernel K p S hS g hg]

instance {R : Type*} [Semiring R] [Module R M] [SMulCommClass ℤ_[p] R M] :
    (tateWithS K p n M S hS).Linear R := by unfold tateWithS; infer_instance

abbrev tateS : Action (GKS S) ℚ_[p] := tateWithS K p n ℚ_[p] S hS

abbrev tateUnr : Action (GKS (pSet K p)) ℚ_[p] :=
  tateS K p n (pSet K p) (Set.Subset.refl _)

abbrev tateK : Action (GK K) ℚ_[p] := (tate p n).res _

variable {K p}

def locTate (ι : qbar →+* Qpbar p) :
    H1 (tateK K p n) →ₗ[ℚ_[p]] H1 ((tateLoc p n).res (localGal K ι)) :=
  H1.pullL _ _ (resK K ι) (continuous_resK K ι)
    (by rw [tateLoc_eq_comp_tate ι]; intros; rfl) _

def infTateS :
    H1 (tateS K p n S hS) →ₗ[ℚ_[p]] H1 (tateK K p n) :=
  H1.pullL _ _ (QuotientGroup.mk' _) QuotientGroup.continuous_mk (fun _ _ => rfl) _

abbrev infTate :
    H1 (tateUnr K p n) →ₗ[ℚ_[p]] H1 (tateK K p n) :=
  infTateS n (pSet K p) (Set.Subset.refl _)

end

end OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate
