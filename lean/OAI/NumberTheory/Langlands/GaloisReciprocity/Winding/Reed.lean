module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Mesh
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Shield
public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace
public import OAI.NumberTheory.Langlands.Score2.SbScore2

/-!
# Disk configuration for one thin band
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections
variable {X : Type*} [Lattice X] [Ranked X] [BT X]
         {Y : Type*} [Lattice Y] [Ranked Y] [BT Y]
         {Z : Type*} [Lattice Z] [Ranked Z] [BT Z]

variable {R : Arith} [R.Coherent] {K : GField} {b : ℝ}
    (A V : R.Bundle)
    (P : BT.Product X Y Z)
    {o : X} {p : Y}
    (Qx : Prism A.Cut o) (Qy : Prism V.Cut p)
    (Q : Prism (A.tensor V).Cut (P.mul o p))

def Blends : Prop :=
  ∀ (F : Score2 A.Cut) (G : Score2 V.Cut),
    Q.send (F.tensor G).toScore = P.mul (Qx.send F.toScore) (Qy.send G.toScore)

variable (slot : Profile K.G → A.Cut) (M : K.G → Score2 V.Cut)

/-- Passive rays specializing marker scores. -/
def tones (i : K.G) (t : ℝ) := Qy.send ((M i).scale t).toScore

/-- Active rays specializing age ramp scores. -/
def Fronts (J : FBand b) (c : ℝ) (r : K.G → ℝ → X) : Prop :=
  ∀ j t, 0 < t → ∃ F : Score2 A.Cut, Qx.send F.toScore = r j t ∧
    F.toScore ≤ 0 ∧ ∀ a, 0 ≤ a → a ≤ c →
      F.toScore.ge (-(t * (J.lower * a))) = slot (stamp J j a)

open Classical in
def orbitTip {G : Type*} [Group G] (k : G → ℝ) (i : G) (d : ℝ) (j : G) :=
  k (i⁻¹ * j) + if j = i then d else 0

/-- Disk condition: literal active fronts, transmission, recovery. -/
def Reed (k : K.G → ℝ) (L : ℝ) (J : FBand b) (c : ℝ)
    (i : K.G) (d η : ℝ) : Prop :=
  ∃ r probes, Fronts A Qx slot J c r ∧
    Shield P o p r (tones V Qy M) L (J.lower * c) i (orbitTip k i d) probes ∧
    Catch (shift o (-(d * (J.lower * (2*c))))) probes (r i d) η

/-- Focusing configuration on arbitrarily short sub-bands at any positive
relative recovery error. -/
def ReedBank (k : K.G → ℝ) (L : ℝ) (I : FBand b) : Prop :=
  ∀ i, ∃ d : ℝ, 0 < d ∧ (∑ j, k j) ≤ d ∧
    ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ J in mesh I,
      Reed A V P Qx Qy slot M k L J c i d (ε * (tile J / Nat.card K.G))

variable {G : Type*} [Group G]

lemma orbitTip_self {k : G → ℝ} (hk : k 1 = 0) (i : G) (d) :
    orbitTip k i d i = d := by simp [orbitTip,hk]

lemma orbitTip_ne (k : G → ℝ) (d : ℝ) {i j : G} (h : j ≠ i) :
    orbitTip k i d j = k (i⁻¹ * j) := by simp [orbitTip,h]

lemma orbitTip_nonneg {k : G → ℝ} (hk : 0 ≤ k) (i : G) {d} (hd : 0 ≤ d) :
    0 ≤ orbitTip k i d := by
  intro j
  unfold orbitTip
  exact add_nonneg (hk _) (by split <;> [exact hd; exact le_rfl])

lemma orbitTip_mono (k : G → ℝ) (i : G) : Monotone (orbitTip k i) := by
  intro s t h j
  unfold orbitTip
  exact add_le_add le_rfl (by split <;> [exact h; exact le_rfl])

lemma sum_orbitTip [Fintype G] (k : G → ℝ) (i : G) (d) :
    (∑ j, orbitTip k i d j) = d + ∑ j, k j := by
  classical
  unfold orbitTip
  rw [Finset.sum_add_distrib,add_comm, Finset.sum_ite_eq' _ i,ite_eq_left (Finset.mem_univ _)]
  exact congrArg (d + ·) (Equiv.sum_comp (Equiv.mulLeft i⁻¹) k)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
