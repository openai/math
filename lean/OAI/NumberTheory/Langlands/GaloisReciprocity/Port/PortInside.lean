module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Port.PortSide
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Port.PortPi

/-!
# Port support
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Port

open Lab

variable {ι : Type} [Finite ι] (a : ι → Alphabet)

def slots (s : Set ι) : Port (fpi (fun i : s => a i)) (fpi a) :=
  select a (.subtype _)

@[simp] theorem get_slots (s : Set ι) (x : fpi a) (i : s) :
    (slots a s).get x i = x i := get_select a _ x i

theorem coord_slots (s : Set ι) (i : s) :
    (coord _ i).trans (slots a s) = coord a i :=
  coord_select a _ i

@[simp] theorem put_slots_in {s : Set ι} {i : ι} (h : i ∈ s) (x : fpi a) (y) :
    (slots a s).put x y i = y ⟨i,h⟩ :=
  put_select a (.subtype _) x y ⟨i,h⟩

@[simp] theorem put_slots_out {s : Set ι} {i : ι} (h : i ∉ s) (x : fpi a) (y) :
    (slots a s).put x y i = x i :=
  put_select_of_notMem a (.subtype (· ∈ s)) (i:=i) (by rintro ⟨j,rfl⟩; exact h j.2) x y

theorem apart_slots {s t : Set ι} (h : Disjoint s t) : (slots a s).Apart (slots a t) := by
  intro _ _ _
  funext i
  by_cases hi : i ∈ s
  · simp [hi, Set.disjoint_left.mp h hi]
  · by_cases ht : i ∈ t <;> simp [hi, ht]

/-- Lives on a set of slots. -/
def Inside {a : ι → Alphabet} {B : Alphabet} (p : Port B (fpi a)) (s : Set ι) : Prop :=
  ∃ q, p = trans q (slots a s)

variable {a} {B C : Alphabet} {p : Port B (fpi a)} {s t : Set ι}

theorem Inside.apart {q : Port C (fpi a)} (hp : p.Inside s) (hq : q.Inside t)
    (h : Disjoint s t) : p.Apart q := by
  obtain ⟨p, rfl⟩ := hp
  obtain ⟨q, rfl⟩ := hq
  exact ((apart_slots _ h).pre_left _).pre_right _

theorem inside_coord {i : ι} (h : i ∈ s) : (coord a i).Inside s :=
  ⟨_, (coord_slots _ s ⟨i,h⟩).symm⟩

theorem inside_of_put
    (out : ∀ x y i, i ∉ s → p.put x y i = x i)
    (inner : ∀ x x', (∀ i, i ∈ s → x i = x' i) →
      ∀ y i, i ∈ s → p.put x y i = p.put x' y i) :
    p.Inside s := by
  unfold Inside
  simp only [eq_comm (a:=p)]
  apply p.factor_put
  intro x x' b y
  funext i
  by_cases hi : i ∈ s
  · simp only [put_slots_in _ hi, get_slots]
    exact inner _ _ (fun j hj => by simp [hj]) y i hi
  · rw [out _ _ _ hi, put_slots_out _ hi, put_slots_out _ hi]

theorem Inside.put_out (h : p.Inside s) (x y) {i} (hi : i ∉ s) : p.put x y i = x i := by
  obtain ⟨q, rfl⟩ := h
  simp [hi]

theorem Inside.get (h : p.Inside s) {x x'} (hx : ∀ i, i ∈ s → x i = x' i) :
    p.get x = p.get x' := by
  obtain ⟨q, rfl⟩ := h
  exact congrArg q.get (funext fun i => by simpa only [get_slots] using hx _ i.2)

theorem Inside.put (h : p.Inside s) {x x'} (hx : ∀ i, i ∈ s → x i = x' i)
    (y) {i} (hi : i ∈ s) : p.put x y i = p.put x' y i := by
  obtain ⟨q, rfl⟩ := h
  rw [put_trans, put_trans, put_slots_in _ hi, put_slots_in _ hi]
  have : (slots a s).get x = (slots a s).get x' := funext fun i => by simpa only [get_slots] using hx _ i.2
  rw [this]

theorem Inside.mono (h : p.Inside s) (st : s ⊆ t) : p.Inside t := by
  apply inside_of_put (fun x y _ hi => h.put_out x y (fun hs => hi (st hs)))
  intro x x' hx y i hi
  by_cases hs : i ∈ s
  · exact h.put (fun _ hj => hx _ (st hj)) y hs
  · rw [h.put_out _ _ hs, h.put_out _ _ hs, hx i hi]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Port
