module

public import OAI.NumberTheory.ShaFiniteness.Pad.Radius
public import OAI.NumberTheory.ShaFiniteness.Twist.Basic
public import OAI.NumberTheory.RankCircuits.Place.Frobenius

/-!
# Ambient lifts, including inertia
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec

open OAI.NumberTheory.RankCircuits Ram OAI.NumberTheory.RankCircuits.EC

variable {K : Amb} {p : Nat.Primes}

def Covers (g : AutC) (σ : Gal(K/ℚ)) : Prop :=
  ∀ x : K, g x = σ x

variable {g h : AutC} {σ τ : Gal(K/ℚ)}

lemma Covers.one : Covers (K:=K) 1 1 := fun _ => rfl

lemma Covers.mul (hg : Covers g σ) (hh : Covers h τ) : Covers (g*h) (σ*τ) :=
  fun x => (congrArg g (hh x)).trans (hg (τ x))

lemma Covers.inv (hg : Covers g σ) : Covers g⁻¹ σ⁻¹ :=
  fun x => g.symm_apply_eq.mpr (by rw [hg]; simp)

lemma Covers.twist {E : Geo} {T : Twist E} {x} (hg : Covers g σ) (hh : Covers h σ)
    (hx : T.Defined K x) : T.twist g x = T.twist h x :=
  hx.twist_congr fun y hy => (hg ⟨y,hy⟩).trans (hh ⟨y,hy⟩).symm

lemma Covers.auto {E : Geo} {x} (hg : Covers g σ) (hh : Covers h σ)
    (hx : x ∈ Defined E K) : E.auto g x = E.auto h x := by
  have hf := hg.inv.mul hh
  rw [inv_mul_cancel] at hf
  have t := hx (g⁻¹*h) (fun y hy => hf ⟨y,hy⟩)
  rw [← t]
  rw [← E.auto_mul, mul_inv_cancel_left, t]

variable [NumberField K] {e : Pad p} {w : FinEmb K p}

def above (σ : Gal(K/ℚ)) : AutC :=
  (embC_surjective K (K.val.comp σ.toAlgHom)).choose

lemma covers_above (σ : Gal(K/ℚ)) : Covers (above σ) σ :=
  fun x => AlgHom.congr_fun (embC_surjective K (K.val.comp σ.toAlgHom)).choose_spec x

lemma lift_inertia (h : IsInertia (padRes K e) σ) :
    ∃ g ∈ inertia e, Covers g σ := by
  have hv : (padRes K e).comp σ ∈ cluster (padRes K e) :=
    mem_cluster.mpr (fun x => h _ (finEmb_norm_le_one ..))
  obtain ⟨a,ha⟩ := cluster_iff.mp hv
  obtain ⟨g,rfl⟩ := mk_surjective a
  exact ⟨g,g.property, fun x => e.injective
    ((emb_mk g x).symm.trans (RingHom.congr_fun ha x))⟩

lemma self_inertia (w : FinEmb K p) (τ : Gal(K/ℚ)) : IsInertia w (τ * τ⁻¹) := by
  rw [mul_inv_cancel]; intro x _; simp

lemma lift_vertical (he : padRes K e = w.comp τ) (h : IsInertia w (σ * τ⁻¹)) :
    ∃ g ∈ inertia e, Covers g (σ⁻¹ * τ) := by
  have hi : IsInertia (padRes K e) (τ⁻¹ * σ) := by
    rw [he]
    intro x hx
    change ‖w (τ (τ⁻¹ (σ x))) - w (τ x)‖ < 1
    have a : ‖w (σ (τ⁻¹ (τ x))) - w (τ x)‖ < 1 := h _ hx
    simpa using a
  obtain ⟨g,hg,hc⟩ := lift_inertia hi
  exact ⟨g⁻¹,(inertia e).inv_mem hg, by simpa using hc.inv⟩

lemma lifts_vertical (he : padRes K e = w.comp τ) :
    ∃ g : Gal(K/ℚ) → AutC, Fixes (g τ) (loc K e) ∧
      ∀ σ, IsInertia w (σ * τ⁻¹) → g σ ∈ inertia e ∧ Covers (g σ) (σ⁻¹ * τ) := by
  choose! g hg hc using fun σ h => lift_vertical he (σ := σ) h
  refine ⟨g,?_,fun σ h => ⟨hg σ h,hc σ h⟩⟩
  have h := self_inertia w τ
  have c := hc τ h
  rw [inv_mul_cancel] at c
  exact fixes_sup.mpr ⟨fun x hx => c ⟨x,hx⟩,hg τ h⟩

end OAI.NumberTheory.ShaFiniteness.Spec
