module

public import OAI.NumberTheory.Langlands.LatticeModifications.WageShelfLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.PoseRectangle
import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Bookshelf

/-! # Shelf on a union of slot sets -/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
universe u

variable {A B W : Badges} (h : CatWords A B W)
include h

public lemma CatWords.slot_wage
    {Leg : Type} [Fintype Leg] {c : ClockData Leg} (s : Schedule c)
    (x : Badge → Chip) (P : Reserve) (d : Disjoint A.slots B.slots) :
    s.wage x P W = s.wage x P A * s.wage x P B := by
  rw [Schedule.wage,Schedule.wage,Schedule.wage,
    h.slot_sigma s d, ← h.cover_slots, Finset.prod_union d, mul_mul_mul_comm]
  congr 1 <;> congr 1
  · exact Finset.prod_congr rfl (fun i hi => by rw [h.slotLeft d hi])
  · exact Finset.prod_congr rfl (fun i hi => by rw [h.symm.slotLeft d.symm hi])

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}


public lemma CatWords.quay {I : Type u} {r : Station I l y} {i}
    {P : r.poses A i} {Q : r.poses B i} {Z : r.poses W i}
    (ha : Z.Projects P) (hb : Z.Projects Q) (n) :
    r.Quay W n i Z ↔ r.Quay A n i P ∧ r.Quay B n i Q := by
  simp only [Station.Quay,h.allows ha hb]
  constructor
  · rintro ⟨⟨a,b⟩,m⟩
    exact ⟨⟨a,fun k => ha.pair k ▸ m _⟩,⟨b,fun k => hb.pair k ▸ m _⟩⟩
  · rintro ⟨⟨a,u⟩,⟨b,v⟩⟩
    refine ⟨⟨a,b⟩,?_⟩
    rintro ⟨k,hk⟩
    rcases Finset.mem_union.mp (h.cover_slots.ge hk) with p | p
    · exact (ha.pair ⟨_,p⟩).symm ▸ u _
    · exact (hb.pair ⟨_,p⟩).symm ▸ v _

namespace Station

open CategoryTheory.Langlands

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}] [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [U.CI]
  [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  (r : Station I l y) (q : ∀ i, Vocalist R p (C i)) (g : Gears) (P : Reserve)

local notation "cart" => r.capsule (fun i => Vocalist.vox (q i)) g P

public lemma shelf_zip [∀ i, Subsingleton (Eval (C i))]
    (d : Disjoint A.slots B.slots) (v : Viewport U)
    {a : (cart A).Valid U} {b : (cart B).Valid U} {w : (cart W).Valid U}
    (sa : ((cart A).dialTone a v).Shelf (r.Home U A) (r.s0.wage r.x P A))
    (sb : ((cart B).dialTone b v).Shelf (r.Home U B) (r.s0.wage r.x P B)) :
    ((cart W).dialTone w v).Shelf (r.Home U W) (r.s0.wage r.x P W) := by
  rw [h.slot_wage _ _ _ d]
  let Q L n : Set (Σ i, r.poses L i) := {x | r.Quay L n x.1 x.2}
  have mono L : Monotone (Q L) := fun _ _ e _ x => Quay.mono x e
  refine Capsule.shelf_iUnion (e := r.capsulePair q g P h d)
    (hx := a) (hy := b) (v := v) (R := Q W) w ?_ (mono A) (mono B) sa sb
  intro n
  exact r.capsuleRectangle q g P h d U _ _ _ (.of_forall fun _ _ _ _ ha hb => h.quay ha hb n)

end Station
end OAI.NumberTheory.Langlands.LatticeModifications
