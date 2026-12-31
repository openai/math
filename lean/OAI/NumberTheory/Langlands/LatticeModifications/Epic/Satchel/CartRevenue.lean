module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Satchel.Cart
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment.Rebate
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shift
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Satchel.CartPrice
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Satchel.Earn

/-!
# Lower bound on the combined price
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic
open Mirror

variable [GenericKit.{0}] {I : Type} {C : I → Ac.{0}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LengthComplete (C i)]
open Filter
open scoped Ac Topology

variable {U : UFrame I}


namespace Satchel

/-- Source condition for the separated lower bound. -/
def Funded {g : I → Gear} {B : ∀ i, (g i).N}
    (X : Satchel C) (U : UFrame I) (m : Shipment g B X.c) (r : ℝ) : Prop :=
  ∃ K, Shipment.Peak U X.c X.s K r ∧ (m.crate X.s U).Special (m.ker K) r

variable {X : Satchel C} {Y : Satchel C} {Z : Satchel C}
variable {g : I → Gear} {B D E : ∀ i, (g i).N}
variable {x : Shipment g B X.c} {y : Shipment g D Y.c} {z : Shipment g E Z.c}
variable {a : X.S → ℝ} {b : Y.S → ℝ} {c : Z.S → ℝ}

private lemma shift_earns
    {r d t : ℝ} (fund : X.Funded U x r)
    (deep : (x.crate X.s U).Deep d) (ht : 0 ≤ t) (td : t ≤ d)
    (ha : 0 ≤ a) (le : ∀ s, a s + t ≤ d)
    {W : I → ℝ} (eq : ∀ᶠ i in U.f, W i = X.s.width i * d) :
    X.Earns U W (fun s => a s + t) ((x.crate X.s U).value a + t*r) r := by
  obtain ⟨K,pk,sp⟩ := fund
  have dt : (x.crate X.s U).Deep t := by
    refine ⟨ht,?_⟩
    filter_upwards [deep.2] with i hi
    exact (mul_le_mul_of_nonneg_left td (X.s.width_pos i).le).trans hi
  have oa : (x.crate X.s U).Room a :=
    ⟨ha,d,deep,fun s => (le_add_of_nonneg_right ht).trans (le s)⟩
  have room : (x.crate X.s U).Room (fun s => a s + t) :=
    ⟨fun s => add_nonneg (ha s) ht,d,deep,le⟩
  rw [← sp.value_shift oa dt room]
  refine earns ?_ room sp.healthy pk
  filter_upwards [eq] with i hi p
  rw [hi]
  exact mul_le_mul_of_nonneg_left (le _) (X.s.width_pos i).le

/-- If raw diamond transactions can be opened with complementary
cushioning shifts then the price is at least the sum of prices
weighted by ordinary reserve volumes. -/
theorem revenue
    (cart : Cart U X Y Z)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (deep : (z.crate Z.s U).Deep (s+t))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (al : ∀ i, a i ≤ s) (bl : ∀ i, b i ≤ t) (cl : ∀ i, c i ≤ s+t)
    {W : I → ℝ} (eq : ∀ᶠ i in U.f, W i = Z.s.width i * (s+t))
    (trade : Opens U X Y Z W (fun i => a i + t) (fun i => b i + s) c)
    {r r' : ℝ} (fx : X.Funded U x r) (fy : Y.Funded U y r')
    (ok : (z.crate Z.s U).Healthy) :
    r'*(x.crate X.s U).value a + r*(y.crate Y.s U).value b ≤
      (z.crate Z.s U).value c := by
  have dx : (x.crate X.s U).Deep (s+t) := by
    refine ⟨deep.1,?_⟩
    filter_upwards [cart.width,deep.2] with i wi hi
    change X.s.width i * _ ≤ _
    rw [wi.1]; exact hi
  have dy : (y.crate Y.s U).Deep (s+t) := by
    refine ⟨deep.1,?_⟩
    filter_upwards [cart.width,deep.2] with i wi hi
    change Y.s.width i * _ ≤ _
    rw [wi.2]; exact hi
  refine le_trans ?_ (price cart trade eq
    (shift_earns fx dx ht (le_add_of_nonneg_left hs) ha (fun i => add_le_add (al i) le_rfl) ?_)
    (shift_earns fy dy hs (le_add_of_nonneg_right ht) hb
      (fun i => (add_le_add (bl i) le_rfl).trans (add_comm t s).le) ?_)
    (upper ?_ ⟨hc,_,deep,cl⟩ ok))
  · apply le_of_eq; ring
  · filter_upwards [cart.width,eq] with i w e
    rwa [w.1]
  · filter_upwards [cart.width,eq] with i w e
    rwa [w.2]
  · filter_upwards [eq] with i e p
    rw [e]
    exact mul_le_mul_of_nonneg_left (cl _) (Z.s.width_pos i).le

end Satchel
end OAI.NumberTheory.Langlands.LatticeModifications.Epic
