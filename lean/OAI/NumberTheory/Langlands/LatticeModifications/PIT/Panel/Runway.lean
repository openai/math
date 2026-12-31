module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Panel.Traffic
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ButtonsWind
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar

/-!
# Functorial panel operation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


namespace Panel
open Supply Finset Mirror Car Stamping
open scoped Ac

variable {J β : Type}
variable {xs : List (J × β)} {a : J × β} {u v w : Finset J}

lemma lit_true {d : β} : lit d w a = true ↔ a.1 ∈ w ∧ a.2 = d := by simp [lit]

lemma unlit (h : Disjoint u v) (d : β) (a : J × β) :
    lit d u a = false ∨ lit d v a = false := by
  cases t : lit d u a
  · exact .inl rfl
  right; rw [← Bool.not_eq_true]
  exact fun s => disjoint_left.mp h (lit_true.mp t).1 (lit_true.mp s).1

lemma more [DecidableEq J] (ha : a ∉ xs) (d : β) (w : Finset J) :
    match lit d w a with
    | true => keys (a :: xs) d w = insert a.1 (keys xs d w) ∧ a.1 ∉ keys xs d w
    | false => keys (a :: xs) d w = keys xs d w := by
  rcases a with ⟨a,b⟩
  cases h : lit d w (a,b)
  · show keys _ d w = _
    ext j; simp only [keys, mem_filter, List.mem_cons, Prod.mk.injEq]
    refine and_congr_right fun hj => or_iff_right fun ⟨e,g⟩ => ?_
    subst j b
    exact Bool.false_ne_true (h.symm.trans (lit_true.mpr ⟨hj,rfl⟩))
  · obtain ⟨ha',e : b = d⟩ := lit_true.mp h
    subst b
    constructor
    · ext j; by_cases e : j = a <;> simp [keys,e,show a ∈ w from ha']
    · simp [keys,ha]


lemma keys_card (ha : a ∉ xs) (d : β) (w : Finset J) :
    (keys (a :: xs) d w).card = (keys xs d w).card + (lit d w a).toNat := by
  classical
  have h := more ha d w
  cases e : lit d w a <;> simp only [e] at h
  · rw [h]; rfl
  · rw [h.1,card_insert_of_notMem h.2]; rfl

lemma keys_all [Finite J] [Finite β] (d : β) (w : Finset J) :
    keys (all J β) d w = w := by ext; simp [keys,all]

variable {B : Bench} {r : Graded B.N Grade} (P : Panel r J β)
variable (pw : Pairwise fun j k => Disjoint (P.word j) (P.word k)) (d : β)
abbrev put (xs : List (J × β)) (d : β) (w : Finset J) := P.bag (keys xs d w)

section
include pw

lemma join [DecidableEq J] (h : Disjoint u v) : CatWords (P.bag u) (P.bag v) (P.bag (u ∪ v)) :=
  ⟨(disjoint_biUnion_left ..).mpr fun _ i => (disjoint_biUnion_right ..).mpr fun _ j =>
    pw (ne_of_mem_of_not_mem i (disjoint_right.mp h j)), (union_biUnion ..).symm⟩

lemma join_keys [DecidableEq J] (h : Disjoint u v) (xs) :
    CatWords (P.put xs d u) (P.put xs d v) (P.put xs d (u ∪ v)) := by
  unfold put keys
  rw [filter_union]
  refine P.join pw (h.mono ?_ ?_) <;> intro j hj <;> simp only [mem_filter] at hj <;> exact hj.1

lemma join_cons (ha : a ∉ xs) (w : Finset J) :
    CatWords (P.put xs d w) (pay (P.word a.1) (lit d w a)) (P.put (a :: xs) d w) := by
  classical
  have h := more ha d w
  unfold put bag
  cases e : lit d w a <;> simp only [e] at h
  · rw [h]; exact ⟨disjoint_empty_right _, union_empty _⟩
  · rw [h.1, biUnion_insert]
    exact ⟨(disjoint_biUnion_left ..).mpr fun _ i =>
      pw (ne_of_mem_of_not_mem i h.2), union_comm ..⟩

end

lemma drive_empty (xs) : P.drive d ∅ xs ∅ = still r _ := by
  induction xs with
  | nil => rw [drive, dite_eq_left rfl]; rfl
  | cons a xs ih =>
    have e : lit d (∅ : Finset J) a = false := by simp [lit]
    rw [drive, e, arrow, show P.bag (keys xs d ∅) = ∅ by simp [keys,bag], ih]
    exact (wrap_still ..).trans (pad_still ..)


lemma seq_drive [DecidableEq J] (pw : Pairwise fun j k => Disjoint (P.word j) (P.word k))
    (h : Disjoint u v) (nodup : xs.Nodup)
    {A C D} (ea : A = P.put xs d u) (ec : C = P.put xs d v) (ed : D = P.put xs d (u ∪ v))
    (e : deg A + deg C = deg D) :
    (auto (P.drive d u xs A)).thenTo (auto (P.drive d v xs C)) e =
      auto (P.drive d (u ∪ v) xs D) := by
  induction xs generalizing A C D with
  | nil =>
    simp [put,bag,keys] at ea ec ed
    subst A C D
    simp only [drive]
    erw [auto_still, regrade_thenTo, id_thenTo]
  | cons a xs ih =>
    subst A C D
    obtain ⟨ha,nd⟩ := List.nodup_cons.mp nodup
    have or_eq : lit d (u ∪ v) a = (lit d u a || lit d v a) := by
      rw [Bool.eq_iff_iff, Bool.or_eq_true]
      simp only [lit_true, mem_union, or_and_right]
    let paydeg (b) := deg (pay (P.word a.1) b)
    have s : paydeg (lit d u a) + paydeg (lit d v a) = paydeg (lit d u a || lit d v a) := by
      rcases unlit h d a with r|r <;> simp [r,paydeg,pay]
    rw [drive, drive, drive]
    erw [auto_wrap _ _ (P.join_cons pw d ha u).add,
      auto_wrap _ _ (P.join_cons pw d ha v).add, or_eq]
    have v' := (P.join_cons pw d ha (u ∪ v)).add
    rw [or_eq] at v'

    erw [auto_wrap _ _ v',
      fuse_seq _ _ _ (P.join_keys pw d h xs).add s v' (auto_commute ..),
      arrow_seq _ _ _ (unlit h d a), ih nd rfl rfl rfl]

section

variable [Finite J] [Finite β]

lemma seq_grab [DecidableEq J] (pw : Pairwise fun j k => Disjoint (P.word j) (P.word k))
    (h : Disjoint u v) (ew : u ∪ v = w)
    (e : deg (P.bag u) + deg (P.bag v) = deg (P.bag w)) :
    (P.grab d u).thenTo (P.grab d v) e = P.grab d w := by
  subst w
  exact P.seq_drive d pw h (nodup_toList _) (by rw [put, keys_all]) (by rw [put, keys_all])
    (by rw [put, keys_all]) _

lemma id_grab :
    P.grab d ∅ = (Car.pure _ _ (aid _)).regrade (by simp [bag]) := by
  have h {A} (e : A = (∅ : Tokens)) (eq : 0 = deg A) :
      auto (P.drive d ∅ (all J β) A) = (Car.pure _ _ (aid _)).regrade eq := by
    subst A
    rw [drive_empty, auto_still]
  exact h (by simp [bag]) _

end

include pw in
lemma grade_split [DecidableEq J] (h : u ⊆ v) :
    deg (P.bag (v \ u)) = deg (P.bag v) - deg (P.bag u) := by
  rw [eq_sub_iff_add_eq, (P.join pw sdiff_disjoint).add, sdiff_union_of_subset h]

variable {I : Type} {M : Machine I} {i : I}

variable (Q : Panel (M.R i) J β)

lemma accepts_drive {G : Guard M} (c : G.Coherent i)
    (pw : Pairwise fun j k => Disjoint (Q.word j) (Q.word k))
    (safe : ∀ j d, G.accepts i (Forge.toCar i (Q.spark j d)))
    (nodup : xs.Nodup) {A} (e : A = Q.put xs d w) :
    G.accepts i (auto (Q.drive d w xs A)) := by
  induction xs generalizing A with
  | nil =>
    simp [put,bag,keys] at e
    subst A
    simp only [drive]
    exact accept_still c _
  | cons a xs ih =>
    subst A
    obtain ⟨ha,nd⟩ := List.nodup_cons.mp nodup
    rw [drive]
    erw [auto_wrap _ _ (Q.join_cons pw d ha w).add]
    refine fuse_accept c _ (ih nd rfl) ?_
    cases lit d w a
    · exact accept_still c _
    · exact safe _ _

variable [Finite J] [Finite β]

theorem accepts_grab {G : Guard M} (c : G.Coherent i)
    (pw : Pairwise fun j k => Disjoint (Q.word j) (Q.word k))
    (safe : ∀ j d, G.accepts i (Forge.toCar i (Q.spark j d)))
    (w : Finset J) :
    G.accepts i (Q.grab d w) :=
  Q.accepts_drive d c pw safe (nodup_toList _) (by rw [put,keys_all])

omit [Finite J] [Finite β] in
lemma rank (h : ∀ j d, B.rank (P.spark j d).carrier = 1) (xs) :
    B.rank (P.ped xs) = 1 := by
  induction xs with
  | nil => exact B.rank_unit
  | cons a xs ih =>
    change B.rank (P.ped xs ⊗ₒ (P.spark a.1 a.2).carrier) = 1
    rw [B.rank_tensor, ih, h, mul_one]

variable [DecidableEq J] (m : M.Mask i → β)
lemma walk (pw : Pairwise fun j k => Disjoint (Q.word j) (Q.word k))
    (j) (h : u ⊆ v) {s} (e : v \ u = s) :
    (Q.rack m).walk j u v = (Q.grab (m j) s).regrade
      (show deg (Q.bag s) = deg (Q.bag v) - deg (Q.bag u) from
        e ▸ Q.grade_split pw h) := by
  subst s
  unfold Rack.walk Rack.take
  split
  · rfl
  · exact False.elim (by rename_i n; exact n (Q.grade_split pw h))

theorem sound (pw : Pairwise fun j k => Disjoint (Q.word j) (Q.word k))
    (h : ∀ j d, (M.bench i).rank (Q.spark j d).carrier = 1) :
    (Q.rack m).Sound where
  rank := Q.rank h _
  disj := pw
  id j w := by
    rw [Q.walk m pw j (Subset.refl _) (show w \ w = ∅ from sdiff_self), Q.id_grab, Car.regrade_regrade]
    rfl
  seq j {u v w} a b := by
    rw [Q.walk m pw j a rfl, Q.walk m pw j b rfl, Q.walk m pw j (a.trans b) rfl]

    have d : Disjoint (v \ u) (w \ v) := disjoint_sdiff_self_right.mono_left sdiff_subset
    have e : v \ u ∪ (w \ v) = w \ u := by
      ext x
      simp only [mem_union,mem_sdiff]
      have p : x ∈ u → x ∈ v := fun k => a k
      have q : x ∈ v → x ∈ w := fun k => b k
      tauto
    have g := (Q.join pw d).add
    rw [e] at g
    erw [← Q.seq_grab (m j) pw d e g, Car.thenTo_change, Ent.seq]
    erw [regrade_thenTo, thenTo_regrade]
    rfl

end Panel
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
