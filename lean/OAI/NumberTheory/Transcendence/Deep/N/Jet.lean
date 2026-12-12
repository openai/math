module

public import OAI.NumberTheory.Transcendence.Deep.N.Kummer

/-! # Truncated period window

For local estimates in paper 1 §§V,N. We isolate the needed properties
of evaluation in a finite period ring. Apart from convenience for the
proofs and synthesis performance, this keeps a small footprint for local
techniques not needing the full theory of comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep
open IntermediateField Polynomial
open Ultrametric

variable {p l : ℕ} [Fact p.Prime]

local notation "K" => PX.K p
local notation "Ω" => PX.C p
local notation "IF" => IntermediateField K Ω

variable (p) in
/-- Galois action for the Gauss field. -/
def PX.localGal : Subgroup (Ω ≃ₐ[K] Ω) where
  carrier := {g | ∀ x, ‖g x‖ = ‖x‖}
  one_mem' _ := rfl
  mul_mem' {_ h} hg hh x := (hg (h x)).trans (hh x)
  inv_mem' {g} hg x := (hg (g.symm x)).symm.trans (congrArg norm (g.apply_symm_apply _))

local notation "G" => PX.localGal p

namespace N

def Fix (g : G) (E : IF) : Prop :=
  ∀ x ∈ E, g.val x = x

lemma Fix.mono {g : G} {E F : IF} (hg : Fix g F) (h : E ≤ F) : Fix g E :=
  fun _ hx => hg _ (h hx)

@[simp] lemma gal_norm (g : G) (x) : ‖g.val x‖ = ‖x‖ := g.property x

namespace Pair

variable {w w' w'' : Pair p} {j k : ℕ}

/-- Agreement through level j. -/
def Near (w w' : Pair p) (j : ℕ) : Prop := w.x j = w'.x j ∧ w.z j = w'.z j

lemma near (w : Pair p) (j : ℕ) : w.Near w j := ⟨rfl,rfl⟩

lemma near_zero (w w' : Pair p) : w.Near w' 0 :=
  ⟨w.xzero.trans w'.xzero.symm, by simpa using (w.zpow 0).trans (w'.zpow 0).symm⟩

lemma Near.symm (h : w.Near w' j) : w'.Near w j :=
  ⟨h.1.symm, h.2.symm⟩

lemma Near.trans (h : w.Near w' j) (h' : w'.Near w'' j) : w.Near w'' j :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

lemma Near.mono (h : w.Near w' k) (hjk : j ≤ k) : w.Near w' j := by
  induction hjk with
  | refl => exact h
  | step _ ih =>
    apply ih
    constructor
    · rw [← w.xsucc,h.1,w'.xsucc]
    · rw [← w.zsucc,h.2,w'.zsucc]

def turn (w : Pair p) (g : G) : Pair p where
  x i := g.val (w.x i)
  z i := g.val (w.z i)
  xzero := by rw [w.xzero, ← PX.map_Xk, g.val.commutes]
  prim i := (w.prim i).map_of_injective (g.val.injective)
  xsucc i := by rw [← map_pow,w.xsucc]
  zsucc i := by rw [← map_pow,w.zsucc]

lemma turn_near (w : Pair p) {g : G} (h : Fix g (w.T j)) : w.Near (w.turn g) j :=
  ⟨(h _ (w.xmem j)).symm, (h _ (w.zmem j)).symm⟩

end Pair

variable (p l) in
/-- An abstract window on the period ring, of length `l`. -/
structure Window where
  R : Type
  [ring : NormedCommRing R]
  [one : NormOneClass R]
  [ultra : IsUltrametricDist R]
  [complete : CompleteSpace R]
  [qp : NormedAlgebra ℚ_[p] R]
  [rat : Algebra ℚ R]
  θ : R →+* Ω
  tx : Pair p → ℕ → R
  tz : Pair p → ℕ → R
  t : Pair p → R
  bound (a) : ‖θ a‖ ≤ ‖a‖
  onto (x) : ‖x‖ ≤ 1 → ∃ a, ‖a‖ ≤ 1 ∧ θ a = x
  nil : (RingHom.ker θ) ^ l = ⊥
  ker (w) (a) : θ a = 0 ↔ t w ∣ a
  symbol :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w, ∀ i : ℕ, i < l → ∀ a, ‖θ a‖ ≤ C * ‖t w ^ i * a‖
  norm_tx (w i) : ‖tx w i‖ ≤ 1
  norm_tz (w i) : ‖tz w i‖ ≤ 1
  norm_t (w) : ‖t w‖ ≤ 1
  θ_tx (w i) : θ (tx w i) = w.x i
  θ_tz (w i) : θ (tz w i) = w.z i
  tx_succ (w i) : tx w (i+1) ^ p = tx w i
  tz_succ (w i) : tz w (i+1) ^ p = tz w i
  formula (w) :
    t w = ∑ i ∈ Finset.range l, ((-1 : ℚ)^(i+1) / i) • (tz w 0 - 1)^i
  act : G → R →+* R
  norm_act (g a) : ‖act g a‖ = ‖a‖
  θ_act (g a) : θ (act g a) = g.val (θ a)
  act_tx (g w i) : act g (tx w i) = tx (w.turn g) i
  act_t (g w) : act g (t w) = t (w.turn g)

namespace Window
attribute [instance] ring one ultra complete qp rat

end Window
end N
end OAI.NumberTheory.Transcendence.Deep
