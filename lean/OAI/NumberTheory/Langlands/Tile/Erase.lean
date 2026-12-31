module

public import OAI.NumberTheory.Langlands.Tile.Stripe
public import OAI.NumberTheory.Langlands.Expose

/-!
# Negative column reading

A negative test for a column hides scalar multiples of the column,
at scalars given by lifts of prefix words. Its sum with the prefix
reading is the cohyperplane reading. This identity is exact on digital
pages, as is the relation across two scales by reduction. The actual
column must have primitive reduction to the prefix, while the further
digits are unrestricted.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Tile

open LinearAlgebra.Langlands

variable {R P S ι : Type} [CommRing R] [CommRing P] [CommRing S]
  (T : Tile R P S) [Fintype ι]

/-- Chosen dual row of a primitive column. -/
def dual (c : ι → P) : ι → P := Classical.epsilon fun d => c ⬝ᵥ d = 1

theorem dual_dot {c : ι → P} (h : PrimitiveVec c) :
    dual c ⬝ᵥ c = 1 := by
  rw [dotProduct_comm]
  exact Classical.epsilon_spec h

/-- Apply a column dual to prefix. -/
def key (c : ι → R) (v : ι → R) : P :=
  dual (T.top ∘ c) ⬝ᵥ (T.top ∘ v)

/-- A letter representing a hidden key. -/
def lift (c : ι → R) (x : P) : ι → R := T.sec x • c

omit [Fintype ι] in
theorem top_lift (c : ι → R) (x : P) :
    T.top ∘ T.lift c x = x • (T.top ∘ c) := by
  ext; simp [lift]

variable {c : ι → R}

theorem key_lift (hc : PrimitiveVec (T.top ∘ c)) (x : P) :
    T.key c (T.lift c x) = x := by
  rw [key, T.top_lift, dotProduct_smul, dual_dot hc, smul_eq_mul, mul_one]

variable (κ : Type)

def keys (c : ι → R) : (κ → ι → R) →+ (κ → P) where
  toFun w := T.key c ∘ w
  map_zero' := funext fun _ => by
    change dual (T.top ∘ c) ⬝ᵥ (T.top ∘ 0) = 0
    rw [show T.top ∘ (0 : ι → R) = 0 by ext; simp, dotProduct_zero]
  map_add' w v := funext fun k => by
    change dual (T.top ∘ c) ⬝ᵥ (T.top ∘ (w k + v k)) = _
    rw [show T.top ∘ (w k + v k) = (T.top ∘ w k) + (T.top ∘ v k) by ext; simp, dotProduct_add]
    rfl

def expose (hc : PrimitiveVec (T.top ∘ c)) : Expose (κ → ι → R) (κ → P) where
  tap := T.keys κ c
  plug x := T.lift c ∘ x
  tap_plug _ := funext fun _ => T.key_lift hc _
  plug_zero := funext fun _ => by simp [lift]

/-- Erase the chosen key; the negative direction is this reading's `negPoint`. -/
def erase (c : ι → R) : Reading (κ → ι → R) := by
  classical
  exact if hc : PrimitiveVec (T.top ∘ c) then (T.expose κ hc).erase else ⊤

theorem erase_eq (hc : PrimitiveVec (T.top ∘ c)) :
    T.erase κ c = (T.expose κ hc).erase := by rw [erase, dite_eq_left hc]

variable {κ} [Finite κ] [Finite R]

theorem energy_erase (hc : PrimitiveVec (T.top ∘ c)) :
    (T.erase κ c).negPoint.energy = Real.log (Nat.card (κ → P)) := by
  rw [erase_eq T κ hc]
  exact (T.expose κ hc).energy_neg

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X]
variable (B : Book (κ → ι → R) X)

theorem erase_add_pre [Finite P] (hc : PrimitiveVec (T.top ∘ c)) :
    coneAdd (B (T.erase κ c).negPoint) (B (T.pre κ ι).point) =
      B ((T.preStripe κ ι).coHyp (T.top ∘ c)).point := by
  rw [T.erase_eq κ hc]
  apply Expose.neg_add
  · rw [Reading.le_def, Partn.le_def]
    intro w v h
    rw [Stripe.coHyp_same]
    refine ⟨trivial, fun k => ⟨T.key c (w k) - T.key c (v k), ?_⟩⟩
    rw [sub_smul, ← T.top_lift, ← T.top_lift]
    rw [Expose.erase_same, sub_eq_sub_iff_sub_eq_sub] at h
    ext i
    change T.top (w k i) - T.top (v k i) =
      T.top (T.lift c (T.key c (w k)) i) - T.top (T.lift c (T.key c (v k)) i)
    rw [← map_sub, ← map_sub]
    exact congrArg _ (congrFun (congrFun h k) i)
  · ext w v
    rw [Partn.same_sup, Expose.digits_same, Stripe.coHyp_same, T.pre_same]
    change ((fun k => dual (T.top ∘ c) ⬝ᵥ T.head w k) =
        (fun k => dual (T.top ∘ c) ⬝ᵥ T.head v k) ∧ True ∧
      ∀ k, ∃ a : P, T.head w k - T.head v k = a • (T.top ∘ c)) ↔ _
    constructor
    · rintro ⟨h, _, hspan⟩
      funext k
      obtain ⟨a, ha⟩ := hspan k
      have hz : dual (T.top ∘ c) ⬝ᵥ T.head w k - dual (T.top ∘ c) ⬝ᵥ T.head v k = 0 :=
        sub_eq_zero.mpr (congrFun h k)
      rw [← dotProduct_sub, ha, dotProduct_smul, dual_dot hc, smul_eq_mul, mul_one] at hz
      rwa [hz, zero_smul, sub_eq_zero] at ha
    · intro h
      rw [h]
      exact ⟨rfl, trivial, fun _ => ⟨0, by simp⟩⟩

variable {M U V : Type} [CommRing M] [Finite M] [CommRing U] [CommRing V]

/-- Add a deeper prefix to the negative reading: gives the shallower-alphabet
positive erasure reading via the deeper prefix. -/
theorem erase_add_deeper (D : Tile R M U) (L : Tile M P V)
    (htop : ∀ x, L.top (D.top x) = T.top x)
    (hsec : ∀ x, D.top (T.sec x) = L.sec x)
    (hc : PrimitiveVec (T.top ∘ c)) :
    coneAdd (B (T.erase κ c).negPoint) (B (D.pre κ ι).point) =
      B (D.through (L.erase κ (D.top ∘ c))).point := by
  have comm (v : ι → R) : L.top ∘ (D.top ∘ v) = T.top ∘ v := funext fun _ => htop _
  have hc' : PrimitiveVec (L.top ∘ (D.top ∘ c)) := by rwa [comm]
  rw [T.erase_eq κ hc, L.erase_eq κ hc']
  refine (T.expose κ hc).neg_add_pre B (D.equipBoth κ ι).left ?_ (L.expose κ hc') ?_ ?_
  · exact fun _ _ => funext fun _ => funext fun _ => map_sub ..
  · intro w
    funext k
    change dual _ ⬝ᵥ (L.top ∘ (D.top ∘ w k)) = _
    rw [comm, comm]
    rfl
  · intro x
    ext k i
    change D.top (T.sec (x k) * c i) = L.sec (x k) * D.top (c i)
    rw [map_mul, hsec]

end OAI.NumberTheory.Langlands.Tile
