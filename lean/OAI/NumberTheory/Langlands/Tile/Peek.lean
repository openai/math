module

public import OAI.NumberTheory.Langlands.Tile.Stripe
public import OAI.NumberTheory.Langlands.Indep

/-!
# Positive suffix reading

The positive test at a high row reads the suffix on applying the actual row.
We scalarize it independently on each repetition. If the tail coefficient
vector is primitive, the reading is balanced, independent of prefix. Thus
adding any coarser prefix reading is again a reading. Adding the full prefix
exactly gives the line of a suffix stripe.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Tile

open LinearAlgebra.Langlands

variable {R P S ι : Type} [CommRing R] [CommRing P] [CommRing S]
  (T : Tile R P S) [Fintype ι]

/-- The high test values. -/
def peeks {κ : Type} (r : ι → R) (w : κ → ι → R) : κ → S :=
  fun k => T.suf (r ⬝ᵥ w k)

theorem peeks_eq_iff {κ : Type} (r : ι → R) {w v : κ → ι → R}
    (h : T.head w = T.head v) :
    T.peeks r w = T.peeks r v ↔
    ∀ k, (T.tail ∘ r) ⬝ᵥ T.rest w k = (T.tail ∘ r) ⬝ᵥ T.rest v k := by
  rw [funext_iff]
  apply forall_congr'
  intro k
  unfold peeks rest
  rw [← sub_eq_zero, T.sub_suf_dot r (congrFun h k), dotProduct_sub, sub_eq_zero]

variable [Finite R] [Finite S] (κ : Type) [Finite κ]
variable {r : ι → R}

theorem equip_peeks (hr : PrimitiveVec (T.tail ∘ r)) :
    Equip (fun w : κ → ι → R => (T.head w, T.peeks r w)) := by
  have hrow := Equip.of_add (fun _ _ => dotProduct_add ..) hr.surjective
  have h : Equip (fun w : κ → ι → R => (T.head w, fun k =>
        (T.tail ∘ r) ⬝ᵥ T.rest w k)) :=
    (Equip.id.prodMap (hrow.pi κ)).comp (T.equipBoth κ ι)
  refine h.relabel fun x y => ?_
  rw [Prod.mk.injEq, Prod.mk.injEq]
  exact and_congr_right fun hp => (T.peeks_eq_iff r hp).trans funext_iff.symm

/-- Suffix reading for a row (default ⊥ on nonprimitive tail). -/
def peek (r : ι → R) : Reading (κ → ι → R) := by
  classical
  exact if h : PrimitiveVec (T.tail ∘ r) then (T.equip_peeks κ h).right.read else ⊥

theorem peek_part (hr : PrimitiveVec (T.tail ∘ r)) :
    (T.peek κ r).part = Partn.ofFun (T.peeks r) := by
  rw [peek, dite_eq_left hr]
  rfl

theorem peek_indep (hr : PrimitiveVec (T.tail ∘ r)) :
    (T.peek κ r).Indep (T.pre κ ι) :=
  Reading.Indep.of_equip (T.equip_peeks κ hr).swap (T.peek_part κ hr).le le_rfl

theorem peek_mass (hr : PrimitiveVec (T.tail ∘ r)) :
    (T.peek κ r).part.mass = Real.log (Nat.card (κ → S)) := by
  rw [Partn.mass, Partn.count_eq (T.peek_part κ hr).symm (T.equip_peeks κ hr).right.surjective]

theorem peek_joint (hr : PrimitiveVec (T.tail ∘ r)) :
    (T.peek_indep κ hr).joint = (T.sufStripe κ ι).line (T.tail ∘ r) := by
  ext w v
  rw [Reading.Indep.joint_part, peek_part T κ hr, Partn.same_sup,
    Partn.same_ofFun, and_comm, pre_same, Stripe.line_same]
  exact and_congr_right fun h => T.peeks_eq_iff r h

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X]
variable {κ} (B : Book (κ → ι → R) X)

theorem peek_add_pre (hr : PrimitiveVec (T.tail ∘ r)) :
    coneAdd (B (T.peek κ r).point) (B (T.pre κ ι).point) =
    B ((T.sufStripe κ ι).line (T.tail ∘ r)).point := by
  rw [B.add_joint (T.peek_indep κ hr), T.peek_joint κ hr]

end OAI.NumberTheory.Langlands.Tile
