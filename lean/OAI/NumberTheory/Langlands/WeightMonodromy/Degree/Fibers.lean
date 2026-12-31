module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Twist
public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Classes
public import OAI.NumberTheory.Langlands.ClosureHom.Open
import OAI.NumberTheory.Langlands.ClosureHom.Correspondence
import OAI.NumberTheory.Langlands.OpenNumberField
import OAI.NumberTheory.Langlands.FRep.ResBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Power

/-!
# Propagation from cyclic components
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open FRep

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {E : IntermediateField ℚ (AlgClosure ℚ)}
  {X V W : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {σ τ : Gal(AlgClosure ℚ/E)}
open Subgroup (zpowers mem_zpowers)
variable {Γ : Type} [Group Γ]
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

/-- An auxiliary field for the component δ. -/
structure Fiber (π : AbsGal F →* Γ) (δ : Γ) where
  K : Type
  [field : Field K]
  [number : NumberField K]
  f : ClosureHom F K
  eqn : f.range = (zpowers δ).comap π

attribute [instance] Fiber.field Fiber.number

/-- Properties of the quotient needed for propagation. -/
structure QuotOK (X : FRep (QpBar p) (AbsGal F)) (π : AbsGal F →* Γ) : Prop where
  surj : Function.Surjective π
  fibers : ∀ s : Set Γ, IsOpen (π ⁻¹' s)
  desc : ∀ {δ} (y : Fiber π δ) {L : Type} [Field L] [NumberField L]
    (f : ClosureHom y.K L) (g : AbsGal L),
    zpowers (π ((f.comp y.f).galMap g)) = zpowers δ → Descend (X.galRes y.f) f

private theorem field (U : OpenSubgroup (AbsGal F)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : ClosureHom F K), f.range = U := by
  obtain ⟨K,_,f,fin,e⟩ := ClosureHom.exists_range U
  let := f.base.toAlgebra
  have : Module.Finite F K := fin
  exact ⟨K,_,NumberField.of_module_finite F K,f,e⟩

variable {π : AbsGal F →* Γ} {δ : Γ}

theorem QuotOK.nonempty (q : QuotOK X π) (δ : Γ) : Nonempty (Fiber π δ) := by
  obtain ⟨K,_,_,f,e⟩ := field ⟨(zpowers δ).comap π, q.fibers (zpowers δ)⟩
  exact ⟨⟨K,f,e⟩⟩

omit [NumberField F] in
theorem Fiber.mem (y : Fiber π δ) (g : AbsGal y.K) :
    π (y.f.galMap g) ∈ zpowers δ := by
  change y.f.galMap g ∈ (zpowers δ).comap π
  rw [← y.eqn]
  exact ⟨g,rfl⟩

/-- Agree on powers on a component. -/
def On (X : FRep (QpBar p) (AbsGal F)) (ι : AlgClosure ℚ →+* QpBar p)
    (σ τ : Gal(AlgClosure ℚ/E)) (y : Fiber π δ) : Prop :=
  ∀ g : AbsGal y.K, π (y.f.galMap g) = δ →
    ∀ n : ℕ, Agree (X.galRes y.f) ι σ τ (g ^ n)

variable [TraceTheorem] [Finite Γ]

theorem On.generator {y : Fiber π δ} (a : On X ι σ τ y) (h : HY X ι E)
    (g : AbsGal y.K) (hg : zpowers (π (y.f.galMap g)) = zpowers δ) :
    Agree (X.galRes y.f) ι σ τ g := by
  intro V W Z b c
  have t := (h.res y.f).tok
  exact closure_minimal (by
    rintro _ ⟨x,n,hx,rfl⟩
    exact a x hx n b c) (isClosed_eq
      (t.ok b.right).1.continuous_char (t.ok c.right).1.continuous_char)
    (generator_mem_closure (π.comp y.f.galMap.toMonoidHom) δ g hg)

theorem On.transfer {y : Fiber π δ} (a : On X ι σ τ y) (q : QuotOK X π) (h : HY X ι E)
    (f : ClosureHom F K) (g : AbsGal K) (hg : zpowers (π (f.galMap g)) = zpowers δ) :
    Agree (X.galRes f) ι σ τ g := by
  -- Take compositum
  let U := (zpowers δ).comap π
  obtain ⟨L,_,_,j,ej⟩ := field ⟨U.comap f.galMap.toMonoidHom,
    (q.fibers (zpowers δ)).preimage f.galMap.continuous⟩
  change j.range = U.comap _ at ej
  have hm : g ∈ j.range := by
    rw [ej]
    change π (f.galMap g) ∈ zpowers δ
    rw [← hg]
    exact mem_zpowers _
  obtain ⟨x,hx⟩ := hm
  change j.galMap x = g at hx
  subst g
  obtain ⟨k,e⟩ := y.f.exists_factor y.f.finite (j.comp f) (by
    rw [y.eqn,ClosureHom.range_comp,ej]
    exact Subgroup.map_comap_le ..)
  -- Pull to compositum, then change restriction
  apply agree_pull j (h.res f)
  rw [galRes_galRes, ← e, ← galRes_galRes]
  rw [← ClosureHom.comp_galMap_apply, ← e] at hg
  apply agree_push k (h.res y.f) (q.desc y k x hg)
  rw [ClosureHom.comp_galMap_apply] at hg
  exact a.generator h _ hg

theorem agree_all (q : QuotOK X π) (h : HY X ι E)
    (y : ∀ i : Classes Γ, Fiber π (delta i))
    (a : ∀ i, On X ι σ τ (y i))
    (f : ClosureHom F K) (g : AbsGal K) :
    Agree (X.galRes f) ι σ τ g := by
  obtain ⟨i,b,e⟩ := cover (π (f.galMap g))
  obtain ⟨c,rfl⟩ := q.surj b
  have t := (a i).transfer q h (f.comp (.auto c⁻¹)) g (by
    rw [ClosureHom.comp_galMap_apply, ClosureHom.auto_galMap_apply,
      inv_inv, map_mul, map_mul, map_inv]
    exact e)
  exact t.iso (X.galRes_iso_of_base rfl)
