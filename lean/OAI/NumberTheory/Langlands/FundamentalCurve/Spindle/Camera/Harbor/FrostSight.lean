module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.PeakLimit
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.FilmNested

/-!
# Seeing strict peaks on frost
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]

variable {D : Ac.{0}} [Abel D] [Measured D] [Tensor D]
namespace Camera.Harbor
variable {a : Camera U Λ H} {Z : D} (p : a.Harbor Z)
variable [U.CI] [LengthComplete D] [Axial S] [EnergyTheory.{0}] [LimAPI.{0,0,0}]
variable {c : Col}

variable {t : Angle M U w} {x : w.channel → ℝ}
variable {b : a.latticeCosts w c} {d : Studio.cut Z w c → EReal}
variable {u v r : a.cord w c}

variable {P : ∀ w E, Sb (S.room w E) → Prop}
variable {Q : Studio.cut Z w c → Prop}

def Ice (P : ∀ w E, Sb (S.room w E) → Prop) (Q : Studio.cut Z w c → Prop) :=
  ∃ g : ∀ i, a.quay w c i → Prop, (∀ i, Frost (a.drum w c i).s (a.drum w c i).g (P _ _) (g i)) ∧
    ∀ K, Q K ↔ ∃ z, p.q z = K ∧ ∀ i, g i (z i)

variable {p}

lemma Ice.clear (h : p.Ice P Q)
    (clr : ∀ W E k, S.Regular W E k → P W E k)
    {K} (hk : p.reg w c K) : Q K := by
  obtain ⟨g,f,e⟩ := h
  obtain ⟨u,rfl,r⟩ := p.flash hk
  apply (e _).mpr
  refine ⟨u,rfl,fun i => ((f i).taps _ (r.sound i).1).mpr ?_⟩
  intro j
  obtain ⟨k,rfl⟩ := (a.dial w c i).k.surjective j
  rw [← (a.dial w c i).cart_read]
  exact clr _ _ _ ((a.dial w c i).clear (r.sound i) k)

variable {b' : a.latticeCosts w c} {d' : Studio.cut Z w c → EReal}

lemma through_pair (s : Song t x b) (h : p.Listening b d)
    (s' : Song t x b') (h' : p.Listening b' d')
    (op : ∀ i, (b i).Opposite (P _ _) (b' i))
    (ice : p.Ice P Q)
    {A B K z} (lo : p.reg w c A) (hi : p.reg w c B)
    (m : Strict A B K (Return d z)) (m' : Strict A B K (Return d' z))
    (g : Q K) :
    ∃ y, p.q y = K ∧ a.Sound y := by
  obtain ⟨u,rfl,hu⟩ := p.flash lo
  obtain ⟨v,rfl,hv,uv⟩ := p.above hu hi (m.box.1.trans m.box.2)
  choose r k peak peak' stable see using fun i => (a.lit s i).beacon (a.lit s' i) (op i)
    (hu.sound i) (hv.sound i) (uv i) z
  have qr := h.strict s hu hv m (r := r) peak
  have qk := h'.strict s' hu hv m' (r := k) peak'
  obtain ⟨f,F,e⟩ := ice
  obtain ⟨c₀,e₀,f₀⟩ := (e _).mp g
  obtain ⟨c₁,e₁,S₁,-,probe⟩ := p.sift (u := r) stable (e₀.trans qr.symm)
  have tap i := ((F i).taps _ (S₁ i)).mp (probe i _
    ⟨(F i).part,fun a b => ⟨(F i).inf a b,(F i).sup a b⟩⟩ (f₀ i))
  obtain ⟨n,hn⟩ := UFrame.CI.exists_tendsto U
  obtain ⟨δ,-,pos,lim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  choose y sound close using fun i => see i _ (S₁ i) (tap i) (δ (n i)) (pos _).1
  refine ⟨y,Eq.trans (Eq.symm ((p.eq_iff r y).mpr ?_)) qr,sound⟩
  have t := (((p.eq_iff r c₁).mp e₁.symm).add ((p.eq_iff k c₁).mp
    ((qk.trans qr.symm).trans e₁.symm))).add (lim.comp hn)
  simp only [add_zero] at t
  exact squeeze_zero (fun _ => rdist_nonneg ..) close t

end Camera.Harbor

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
