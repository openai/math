module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Duo
public import OAI.NumberTheory.RankCircuits.XL.Auto.Components

/-!
# Action on sections

Given a smooth action of Duo on the fiber compatible with positive-rational
action, descend an action of the base group to sections commuting with adelic
action. Smoothness on dpos kernel suffices.

We give `act` as a total definition independent of smoothness or
compatibility hypotheses, using trivial action as a fallback;
it unconditionally commutes with adelic action.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


namespace Sect

variable {B : Type*} [Group B]

section

variable (χ : B →* UnitHat) (X : Type*) [MulAction QG X] [MulAction (Duo χ) X]

/-- Compatibility needed for descent. -/
structure Linked : Prop where
  rat : ∀ γ (x : X), Duo.rat χ γ • x = γ • x
  base_one : ∀ (a : Duo χ), a.base = 1 → ∀ (s : Sect X) g,
    s (a.ga * g) = a • s g

end

/-- Lift to the positive kernel. -/
def ratKer : QG →* dpos.ker := irat.codRestrict dpos.ker dpos_irat

lemma dense_ratKer : DenseRange ratKer := by
  intro x
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
    ← Set.range_comp]
  exact (mem_closure_irat x.val).mpr x.property

section

variable {χ : B →* UnitHat} {X : Type*} [MulAction QG X] [MulAction (Duo χ) X]

lemma linked_of_kernel
    (rat : ∀ γ (x : X), Duo.rat χ γ • x = γ • x)
    (h : ∀ x : X, ∀ᶠ k in 𝓝 1, Duo.incl χ k • x = x) :
    Linked χ X := by
  refine ⟨rat, ?_⟩
  intro a ha s g
  obtain ⟨k,rfl⟩ := Duo.exists_incl ha
  have t : Tendsto (fun j => k⁻¹ * j) (𝓝 k) (𝓝 1) := by
    simpa using (continuous_id'.tendsto k).const_mul k⁻¹
  have u := (continuous_subtype_val.tendsto k).mul_const g
  obtain ⟨_,⟨e,f⟩,γ,rfl⟩ := mem_closure_iff_nhds.mp (dense_ratKer k) _
    ((t.eventually (h (s g))).and (u.eventually (s.locally _)))
  have e' : Duo.incl χ (ratKer γ) • s g = Duo.incl χ k • s g := by
    simpa [mul_smul,inv_smul_eq_iff] using e
  rw [Duo.incl_ga, ← e']
  change _ = Duo.rat χ γ • s g
  rw [rat, ← s.equiv]
  exact f.symm

lemma linked_of_smooth [TopologicalSpace B]
    (rat : ∀ γ (x : X), Duo.rat χ γ • x = γ • x)
    (h : ∀ x : X, ∀ᶠ a : Duo χ in 𝓝 1, a • x = x) :
    Linked χ X := by
  apply linked_of_kernel rat
  intro x
  have t : Tendsto (Duo.incl χ) (𝓝 1) (𝓝 1) := by
    simpa using (Duo.continuous_incl (χ := χ)).tendsto 1
  exact t.eventually (h x)

lemma Linked.congr (h : Linked χ X) {a b : Duo χ} (e : a.base = b.base)
    (s : Sect X) (g : GA) :
    a • s (a.ga⁻¹ * g) = b • s (b.ga⁻¹ * g) := by
  rw [← inv_smul_eq_iff, ← mul_smul, ← h.base_one (b⁻¹ * a) (by simp [e])]
  simp

def pull (h : Linked χ X) (a : Duo χ) (s : Sect X) : Sect X where
  toFun g := a • s (a.ga⁻¹ * g)
  smooth := s.smooth.mono (by
    intro u hu g
    rw [← mul_assoc]
    exact congrArg (a • ·) (hu _))
  equivariance γ g := by
    have e : a.base = (Duo.rat χ γ * a).base := by simp
    rw [h.congr e, mul_smul, h.rat, Duo.mul_ga, Duo.rat_ga]
    simp [mul_assoc]

end

variable (R : Type*) [Semiring R] (χ : B →* UnitHat) (X : Type*)
    [AddCommGroup X] [DistribMulAction QG X] [DistribMulAction (Duo χ) X]
    [Module R X] [SMulCommClass QG R X] [SMulCommClass (Duo χ) R X]

def pullL (h : Linked χ X) (a : Duo χ) : Module.End R (Sect X) where
  toFun := pull h a
  map_add' _ _ := Sect.ext fun _ => smul_add a _ _
  map_smul' r _ := Sect.ext fun _ => smul_comm a r _

lemma pullL_apply (h : Linked χ X) (a : Duo χ) (s : Sect X) (g : GA) :
    pullL R χ X h a s g = a • s (a.ga⁻¹ * g) := rfl

def pullHom (h : Linked χ X) : Duo χ →* Module.End R (Sect X) where
  toFun := pullL R χ X h
  map_one' := LinearMap.ext fun s => Sect.ext fun g => by simp [pullL_apply]
  map_mul' _ _ := LinearMap.ext fun s => Sect.ext fun g => by
    simp [pullL_apply,mul_smul,mul_assoc]

open scoped Classical in
/-- Action on sections; trivial if not linked. -/
def act : B →* Module.End R (Sect X) :=
  if h : Linked χ X then (pullHom R χ X h).comp (Duo.diag χ) else 1

lemma act_shift (b : B) (g : GA) (s : Sect X) :
    act R χ X b (g • s) = g • act R χ X b s := by
  unfold act
  split
  · next h =>
      apply Sect.ext
      intro k
      simp [pullHom,pullL_apply,mul_assoc]
  · rfl

variable {χ X}

lemma act_apply (h : Linked χ X) (a : Duo χ) (s : Sect X) (g : GA) :
    act R χ X a.base s g = a • s (a.ga⁻¹ * g) := by
  rw [act,dite_eq_left h]
  exact h.congr (Duo.diag_base χ a.base) s g

lemma act_mul_apply (h : Linked χ X) (a : Duo χ) (s : Sect X) (g : GA) :
    act R χ X a.base s (a.ga * g) = a • s g := by
  rw [act_apply R h, inv_mul_cancel_left]

variable [TopologicalSpace B]

lemma act_smooth (c : Continuous χ)
    (h : ∀ x : X, ∀ᶠ a : Duo χ in 𝓝 1, a • x = x) (s : Sect X) :
    ∀ᶠ b in 𝓝 1, act R χ X b s = s := by
  by_cases link : Linked χ X
  swap
  · rw [act,dite_eq_right link]
    exact Eventually.of_forall fun _ => rfl
  have t : Tendsto (Duo.diag χ) (𝓝 1) (𝓝 1) := by
    simpa using (Duo.continuous_diag c).tendsto 1
  have e (g : GA) : ∀ᶠ b in 𝓝 1, act R χ X b s g = s g := by
    have v : Tendsto (fun b => (Duo.diag χ b).ga⁻¹ * g) (𝓝 1) (𝓝 g) := by
      simpa [Function.comp_def] using (((Duo.continuous_ga.tendsto 1).comp t).inv.mul_const g)
    filter_upwards [t.eventually (h (s g)), v.eventually (s.locally g)] with b hb hg
    exact (act_apply R link (Duo.diag χ b) s g).trans (by rwa [hg])
  obtain ⟨N,hN,f⟩ := exists_fixed_full s
  have : NeZero N := ⟨hN⟩
  filter_upwards [eventually_all.mpr fun i => e (ig (compRep N i))] with b hb
  exact (cover_comp N).ext (f.map _ (act_shift R χ X b)) f hb

end Sect

end OAI.NumberTheory.RankCircuits.XL.Auto
