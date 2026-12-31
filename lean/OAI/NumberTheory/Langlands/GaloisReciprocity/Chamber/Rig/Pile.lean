module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Stack
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Scan

/-!
# Stack port calculations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

variable {I : Type} {U : UFrame I} {R ι : Type} [CommRing R] [Fintype ι]
  (b : Rig U R ι)

namespace Rig
variable (s : Set ι) (u : ι → b.Sensor)

def pile : b.Pick :=
  ⟨_, fun i a => (b i).pile s (fun j => u j i a)⟩

lemma tag_pile (t) : (b.pile s u).tag t = b.stack s u t := rfl

lemma pile_zero : b.pile s 0 = b.axes s := by
  unfold pile axes front
  congr 1; funext i a
  apply Port.ext
  intro x y
  refine Prod.ext rfl ?_
  funext j
  simp only [Port.put_trans, Port.get_right, Port.put_right, DigitPack.axes]
  by_cases h : j ∈ s
  · rw [Bank.put_pile_in _ _ _ _ _ h, Port.put_slots_in _ h]
    exact sub_zero _
  rw [Bank.put_pile_out _ _ _ _ _ h, Port.put_slots_out _ h]

lemma same_pile (i a x y) :
    (b.pile s u).Same i a x y ↔
    ∀ j ∈ s, x.2 j + u j i a x.1 = y.2 j + u j i a y.1 := by
  simp only [pile, Pick.Same, funext_iff, Bank.get_pile, Subtype.forall]

def outside (i) (x y : (b i).Label) : Prop :=
  x.1 = y.1 ∧ ∀ j, j ∉ s → x.2 j = y.2 j

lemma put_outside (i a x y) :
    b.outside s i (((b.pile s u).port i a).put x y) x :=
  ⟨rfl, fun _ => (b i).put_pile_out s _ _ _⟩

lemma orbit_of_outside (p : b.Pick)
    (h : ∀ i a x y, p.Same i a x y → (b.pile s u).Same i a x y)
    (k : ∀ i a x y, b.outside s i ((p.port i a).put x y) x) (i a x y) :
    p.Orbit i a x y ↔ b.outside s i y x := by
  constructor
  · intro e; unfold Pick.Orbit at e; rw [← e]; apply k
  rintro ⟨hy,oy⟩
  obtain ⟨hp,op⟩ := k i a x ((p.port i a).get y)
  refine Prod.ext (hp.trans hy.symm) (funext fun j => ?_)
  by_cases hj : j ∈ s
  · have e := (b.same_pile s u i a _ y).mp (h i a _ y ((p.port i a).get_put x _)) j hj
    rwa [hp, hy, add_left_inj] at e
  rw [op j hj, oy j hj]

lemma orbit_pile (i a x y) :
    (b.pile s u).Orbit i a x y ↔ b.outside s i y x :=
  b.orbit_of_outside s u _ (fun _ _ _ _ => id) (b.put_outside s u) ..

lemma stack_cold : b.stack s u (-1) = b.stack s 0 (-1) :=
  Pick.cold (p:=b.pile s u) (q:=b.pile s 0) (fun _ _ _ _ => by rw [b.orbit_pile, b.orbit_pile])

lemma stack_congr {u v : ι → b.Sensor} (e : ∀ j ∈ s, u j = v j) :
    b.stack s u 1 = b.stack s v 1 := by
  rw [← b.tag_pile, ← b.tag_pile]
  apply Pick.hot
  intro i a x y; rw [b.same_pile, b.same_pile]
  exact forall₂_congr fun j hj => by rw [e j hj]

lemma stack_empty (t) : b.stack ∅ u t = 0 := by
  funext i a
  let : Subsingleton ((b i).g.Mark (∅ : Set ι)) :=
    inferInstanceAs (Subsingleton (↑(∅ : Set ι) → (b i).g.S))
  exact (b i).T.tag_trivial _ _

section
variable [DecidableEq ι]

lemma stack_singleton (j) : b.stack {j} u 1 = b.row j (u j) := by
  rw [← b.tag_pile, ← Line.hot_single]
  apply Pick.hot
  intro i a x y
  simp [b.same_pile, Line.same, Line.single_dot]

lemma stack_axis (j t) : b.stack {j} 0 t = b.axis j t := by
  rw [← b.tag_pile, b.pile_zero, b.tag_axes_singleton, b.tag_coord]

end

variable {s} {t : Set ι}

set_option backward.isDefEq.respectTransparency.types false in
lemma apart_pile (v) (h : Disjoint s t) :
    (b.pile s u).Apart (b.pile t v) := by
  intro i a x y z
  refine Prod.ext rfl (funext fun j => ?_)
  simp only [pile]
  by_cases e : j ∈ s
  · simp only [Bank.put_pile_in _ _ _ _ _ e,
      Bank.put_pile_out _ _ _ _ _ (Set.disjoint_left.mp h e), Bank.put_pile_fst]
  simp only [Bank.put_pile_out _ _ _ _ _ e]
  by_cases f : j ∈ t
  · simp only [Bank.put_pile_in _ _ _ _ _ f, Bank.put_pile_fst]
  simp only [Bank.put_pile_out _ _ _ _ _ f, Bank.put_pile_out _ _ _ _ _ e]

lemma sub_pile (h : s ⊆ t) :
    (b.pile s u).Sub (b.pile t u) := by
  intro i a
  let α : ι → Alphabet := fun _ => (b i).g.Solo
  have k : (Port.slots α s).Inside s := ⟨.refl _, by simp⟩
  obtain ⟨p,e⟩ := k.mono h
  unfold α at e
  exact ⟨p, by simp only [pile, Bank.pile, e, Port.trans_assoc]⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma pile_union (h : Disjoint s t) :
    (b.pile (s ∪ t) u).tag 1 = (b.apart_pile u u h).sum.tag 1 ∧
    (b.pile (s ∪ t) u).tag (-1) = (b.apart_pile u u h).sum.tag (-1) := by
  have e (i a x y) : (b.pile (s ∪ t) u).Same i a x y ↔
      (b.apart_pile u u h).sum.Same i a x y := by
    simp only [Pick.Apart.same, same_pile, Set.mem_union, or_imp, forall_and]
  refine ⟨Pick.hot e, Pick.cold (fun i a x y => ?_)⟩
  rw [b.orbit_pile]
  symm
  apply b.orbit_of_outside (s ∪ t) u _ (fun _ _ _ _ => (e ..).mpr)
  intro i a x y
  refine ⟨rfl, fun j hj => ?_⟩
  simp only [Set.mem_union, not_or] at hj
  simp only [Pick.Apart.sum, Port.Apart.put_pair]
  rw [(b.put_outside s u i a _ _).2 j hj.1, (b.put_outside t u i a _ _).2 j hj.2]

variable {b} {r : ℝ}

lemma Rates.pile (k : b.Rates r) (s : Set ι) (u) :
    (b.pile s u).Rate s.ncard := by
  exact k.axes s

lemma Rates.gauss_stack (k : b.Rates r) (s : Set ι) (u) :
    b.Gauss (b.stack s u 1) s.ncard := by
  simpa only [one_pow, one_mul, tag_pile] using (k.pile s u).gauss 1

lemma Rates.pair_stack (k : b.Rates r) (h : t ⊆ s) (u) (z) :
    b.PairLower (b.stack s u 1) (b.stack t u z) (z * t.ncard) := by
  refine pairLower_of ((k.pile t u).const_mul z) (.of_forall fun i a => ?_)
  obtain ⟨p,e⟩ := b.sub_pile u h i a
  simp only [← b.tag_pile, Pick.tag, e, Thermal.pair_tag_trans, one_mul, Pick.mass]
  exact le_rfl

lemma pair_stack_apart (h : Disjoint s t) (u v : ι → b.Sensor) (z w) :
    b.PairLower (b.stack s u z) (b.stack t v w) 0 :=
  fun _ hd => .of_forall fun i a => hd.le.trans
    ((b i).T.pair_tag_apart (b.apart_pile u v h i a) z w).ge

end Rig

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
