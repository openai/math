module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.LogPrice
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Label
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.CompactSelection

/-!
# Selection of a family of prices with sharp label bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

abbrev die (s : Finset Plane) := sh s (ZMod 2)

abbrev face (K : Subfield ℂ) (s : Finset Plane) := shared s (ZMod 2) K

def par (t : ℝ) (s : Finset Plane) := (width s + t/2) * Real.log 2

/-- label redemption goal -/
def LabelApprox (K : Subfield ℂ) (v : Profile) (t : ℝ) : Prop :=
  ∀ s : Finset Plane, s.Nonempty → ∀ ε : ℝ, 0 < ε →
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (z : I → Plane),
    ∃ (A : Type) (_ : Finite A) (_ : Nonempty A) (L : Layout Plane A) (y : A → K),
      NonzeroIntegral y ∧ ∀ σ (P : LocalPrice v (some σ) t),
        P.log L y - frost v L y ≤
        ∑ i, (P.log ((die s).map (z i + ·)) (face K s) - par t s + ε)

variable [NumberField K]

def scores (K : Subfield ℂ) [NumberField K] (v : Profile) (t : ℝ) :
    AddSubmonoid (LocalFamily K v t → ℝ) where
  carrier := {f | ∃ (A : Type) (_ : Finite A) (_ : Nonempty A)
    (L : Layout Plane A) (x : A → K), NonzeroIntegral x ∧ f = surplus L x}
  zero_mem' := ⟨Unit, inferInstance, inferInstance, ground,1,sturdy_ground,
    funext fun p => (surplus_ground p).symm⟩
  add_mem' := by
    rintro _ _ ⟨A,_,_,L,x,hx,rfl⟩ ⟨B,_,_,N,y,hy,rfl⟩
    exact ⟨A × B,inferInstance,inferInstance,L.prod N,_,sturdy_mul hx hy,
      funext fun p => (surplus_mul L N hx.ne hy.ne p).symm⟩

def scoreSystem (hb : Height K v) (hv : v.Tight) (hk : Stable v) (ht : 0 < t) :
    ScoreSystem Plane (LocalFamily K v t) where
  shift := LocalFamily.shift hk
  base p := funext fun c => Subtype.ext ((priceAt p c).shift_zero hk)
  compose z y p := funext fun c => Subtype.ext ((priceAt p c).shift_add hk z y)
  score := scores K v t
  stable := by
    rintro _ ⟨A,_,_,L,x,hx,rfl⟩ z
    exact ⟨A,inferInstance,inferInstance,L.map (z + ·),x,hx,
      funext fun p => surplus_shift hk z p L x⟩
  win := by
    rintro _ ⟨A,_,_,L,x,hx,rfl⟩
    exact surplus_survives hb hv ht L hx

/-- Shortfall with sign (nonpositive) -/
def dent (s : Finset Plane) (p : LocalFamily K v t) := arch p (die s) (face K s) - par t s

variable (hb : Height K v) (hv : v.Tight) (hk : Stable v) (ht : 0 < t)

omit [NumberField K] in
lemma die_le (hv : v.Tight) (hs : s.Nonempty) {σ : K →+* ℂ} (P : LocalPrice v (some σ) t) :
    P.log (die s) (face K s) ≤ par t s := by
  apply LocalPrice.log_le (label_ne _ _)
  rw [par,two_exp]
  simpa [LocalPrice.label,ZMod.card] using P.label_le hv hs (ZMod 2)

lemma dent_penalty (h : LabelApprox K v t) (hs : s.Nonempty) :
    dent s ∈ (scoreSystem hb hv hk ht).penalties := by
  refine ⟨?_, (continuous_arch ..).sub continuous_const, ?_⟩
  · intro ε he
    obtain ⟨I,_,_,z,A,_,_,L,y,hy,w⟩ := h s hs ε he
    refine ⟨I,inferInstance,inferInstance,z,surplus L y,
      ⟨A,inferInstance,inferInstance,L,y,hy,rfl⟩, fun p => ?_⟩
    have gain := Finset.expect_le_expect (s := Finset.univ)
      (fun σ _ => w σ (priceAt p (some σ)))
    rw [Finset.expect_sum_comm] at gain
    simp only [Finset.expect_add_distrib,Finset.expect_sub_distrib,Fintype.expect_const] at gain
    refine le_trans ?_ gain
    unfold surplus arch
    linarith only [dy_sturdy (priceAt p none) L hy]
  · intro p
    refine sub_nonpos.mpr ?_
    unfold arch
    rw [← Fintype.expect_const (ι := K →+* ℂ) (par t s)]
    exact Finset.expect_le_expect fun _ _ => die_le hv hs _

def SharpSelection (K : Subfield ℂ) [NumberField K] (v : Profile) (t : ℝ) : Prop :=
  ∀ {A : Type} [Finite A] [Nonempty A] (L : Layout Plane A) (x : A → K), NonzeroIntegral x →
    ∃ p : LocalFamily K v t, 0 ≤ surplus L x p ∧ ∀ σ, (priceAt p (some σ)).Sharp

include hb hv hk ht in
theorem balance (h : LabelApprox K v t) : SharpSelection K v t := by
  let E := scoreSystem hb hv hk ht
  intro A _ _ L x hx
  obtain ⟨p,hp,sat⟩ := E.saturate (continuous_surplus L x)
    (E.score_approx ⟨A,inferInstance,inferInstance,L,x,hx,rfl⟩)
  refine ⟨p,hp, fun σ s hs => ?_⟩
  have hz : (𝔼 i, ((priceAt p (some i)).log (die s) (face K s) - par t s)) = 0 := by
    rw [Finset.expect_sub_distrib,Fintype.expect_const]
    exact sat _ (dent_penalty hb hv hk ht h hs)
  have eq := sub_eq_zero.mp ((Finset.expect_eq_zero_iff_of_nonpos
    (fun i _ => sub_nonpos.mpr (die_le hv hs (priceAt p (some i))))).mp hz σ (Finset.mem_univ _))
  change (priceAt p (some σ)).ρ (die s) (face K s) = _
  rw [← LocalPrice.exp_log _ _ (label_ne _ _),eq,par,two_exp]

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
