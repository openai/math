module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.Draw.Drawing
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ghost
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pier
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Marks

/-!
# Kite frame and annual materials
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.Draw

open Supply

variable {I : Type} {M : Machine I} {i : I}

theorem annual_glide {p q} {f : Mat (M.R i) (M.bench i).A p q} :
    Glide (annual _ (M.R i)) () f ↔ Glide M i f := by
  constructor
  · rintro (⟨A,B,D,X,a,b,v,m,h⟩|k)
    · exact .inl ⟨A,B,D,X,⟨a.idx,a.pos⟩,⟨b.idx,b.pos⟩,v,m,h.diag,h.off⟩
    · exact .inr k
  · rintro (⟨A,B,D,X,a,b,v,m,h⟩|k)
    · exact .inl ⟨A,B,D,X,⟨a.idx,a.pos⟩,⟨b.idx,b.pos⟩,v,m,h.diag,h.off⟩
    · exact .inr k

variable {b : Bank} {m n : Marker} {v : Scale}
  {X Y : M.N i} {Z : Fin b.n → M.N i} {r : (M.bench i).S.Region}

theorem Arm.annual_valid {a : Arm _ (M.R i) b m v X Z} :
    a.Valid (annual _ (M.R i)) () r ↔ a.Valid M i r :=
  ⟨fun h => ⟨⟨h.rim.1,annual_glide.mp h.rim.2⟩,h.post,h.row⟩,
   fun h => ⟨⟨h.rim.1,annual_glide.mpr h.rim.2⟩,h.post,h.row⟩⟩

theorem Layer.annual_good {d : Layer _ (M.R i) b m n v X Y} :
    d.Good (annual _ (M.R i)) () r ↔ d.Good M i r :=
  ⟨fun h => ⟨h.rank,Arm.annual_valid.mp h.left,Arm.annual_valid.mp h.right⟩,
   fun h => ⟨h.rank,Arm.annual_valid.mpr h.left,Arm.annual_valid.mpr h.right⟩⟩

theorem pool_slots (m : Marker) : (pool m).template.slots = m.slots := by
  unfold pool; split <;> rfl

theorem pool_addr (m : Marker) : (pool m).template.addr = m.addr := by
  unfold pool; split <;> rfl

theorem marker_blank (h : m.slots = ∅) : m.word = ∅ := by simp [Marker.word,h]

theorem word_blank (h : b.template.slots = ∅) (j) : b.word j = ∅ :=
  marker_blank h

theorem union_blank (h : b.template.slots = ∅) : b.union = ∅ := by ext; simp [Bank.union, word_blank h]

theorem tab_degree (b m j) :
    deg (b.word j) + deg (tab b m j) = deg (face b m) := by
  unfold tab
  have e : b.word j ⊆ face b m := (b.subset j).trans Finset.subset_union_right
  rw [← deg_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset e]

theorem face_plain (b m) : (face b m).Plain := m.plain.union b.plain

theorem tab_plain (b m j) : (tab b m j).Plain := (face_plain b m).mono Finset.sdiff_subset

theorem goal_nonneg (B b m n v X Y j) : 0 ≤ goal B b m n v X Y j :=
  div_nonneg ((mul_nonneg (Scale.unit_pos ..).le (Bench.rank_nonneg ..)).trans le_sup_left)
    (mul_nonneg (Nat.cast_nonneg _) (Scale.unit_pos ..).le)

variable (m b v X)

private theorem arm [SpliceKit] {z : ℝ}
    (hr : (M.bench i).S.Bank r) (S : Spigot.Supply (M.bench i).rank)
    (h : v.unit m * (M.bench i).rank X ≤ z)
    (e : b.template.slots = m.slots) :
    ∃ a : Arm _ (M.R i) b m v X (fun j => castAux _ (z / (b.n * v.unit (b.mark j)))),
      a.Valid M i r := by
  let p := rubber m X
  let q := wing _ b m X
  obtain ⟨f,g,k⟩ := gild_subset (M := M) S hr
    (⟨.refl _,fun _ => ⟨rfl,.refl _⟩⟩ : Dial M i p (fun _ : Unit => m.word) (fun _ => X))
    (⟨.refl _,fun _ => ⟨rfl,.refl _⟩⟩ : Dial M i q (fun _ : Unit => face b m) (fun _ => X))
    (fun _ => Finset.subset_union_left)
  obtain ⟨d,dd,_,ds⟩ := core_ghost (b := b) (M.R i) hr X h (Splice.number _).symm
  by_cases l : m.slots = ∅
  · obtain ⟨t,s,a⟩ := Straight.compare (M := M) (p := ghost _ b m v X) (q := q)
      (d := deg ∅) hr
      (fun jk => by simp only [ghost,word_blank (e.trans l)])
      (fun _ => by
        change deg (face b m) = _
        simp [face,marker_blank l,union_blank (e.trans l)])
    exact ⟨⟨f,d,t⟩,⟨k,.inl g⟩,⟨dd,_,.inr ds⟩,a,.inl s⟩
  · obtain ⟨t,a,c⟩ := SpliceKit.paper M i b.word (tab b m)
      (b.copies v m) (face b m) X _ S hr (tab_degree b m)
    exact ⟨⟨f,d,t⟩,⟨k,.inl g⟩,⟨dd,_,.inr ds⟩,a,.inr ⟨l,c⟩⟩

theorem layer_exists [SpliceKit] (hr : (M.bench i).S.Bank r) (S : Spigot.Supply (M.bench i).rank)
    (e : b.template.slots = m.slots) (g : b.template.slots = n.slots) :
    ∃ d : Layer _ (M.R i) b m n v X Y, d.Good M i r := by
  let z := target _ m n v X Y
  obtain ⟨a,h⟩ := arm b m v X (z := z) hr S le_sup_left e
  obtain ⟨c,k⟩ := arm b n v Y (z := z) hr S le_sup_right g
  exact ⟨⟨_,a,c⟩,fun j => rank_cast _ (goal_nonneg _ b m n v X Y j),h,k⟩

variable {m b v X}
  (B : Bench) (R : Graded B.N Grade) (b : Bank) (m n : Marker)
  (v : Scale) (X Y : B.N) (r : B.S.Region)

instance : Nonempty (Layer B R b m n v X Y) :=
  ⟨⟨fun _ => X,⟨0,0,0⟩,⟨0,0,0⟩⟩⟩

def make : Layer B R b m n v X Y :=
  Classical.epsilon fun d => d.Good (annual B R) () r

/-- The mill built from these materials. -/
def mill : Mill where
  make B R m n X Y first v r := (make B R (bank m n first) m n v X Y r).model

theorem dynamic [SpliceKit] [Trace] : mill.Dynamic := by
  intro I M s p hp a c t r ha hc h k banked
  let d : Reel s a c := fun i => make _ _ _ _ _ _ _ _ (r i)
  exact Trace.range (d := d) hp ha hc h k (by
    filter_upwards [ha.mark,hc.mark,banked] with i e g hr
    apply Layer.annual_good.mp
    refine Classical.epsilon_spec (p := fun d => Layer.Good (annual _ (M.R i)) () d (r i)) ?_
    obtain ⟨l,ll⟩ := layer_exists (M := M) (n := c.mark i) (Y := c.aux i)
      (reserve s a c i) (a.mark i) (s.s i) (a.aux i) hr (hp.full i).supply
      (by unfold reserve bank; rw [pool_slots]; split <;> simp [e.1,g.1])
      (by unfold reserve bank; rw [pool_slots]; split <;> simp [e.1,g.1])
    exact ⟨l,Layer.annual_good.mpr ll⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.Draw
