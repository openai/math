module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Greeting
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Pinned.Pin
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Glide
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-! Audience as a moment. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk
open PIT Supply Filter
open scoped Topology Ac

variable {I : Type} {M : Machine I} {L : Lamps M}
variable {r : PIT.Station I} {x : Qty}
variable {m : I → Marker} {c : ℝ}

lemma Speaking.moment (trim : r.trim = RoleSpare r.U) {a : Client M}
    (h : Speaking r x a m c) :
    Moment r a.box x (fun i => (a.A i).width) m c where
  near := h.ord.width
  allowed := Batch.use_word .. ▸ h.ord.allowed
  spare := by simpa only [Client.box,Batch.use_word,trim] using h.ord.trim
  deck := by
    filter_upwards [h.ord.marked,h.ord.gate] with i m g
    refine ⟨fun j => ?_,m.2,g⟩
    rw [Batch.word_term]; exact ⟨rfl,m.1,rfl⟩
  mass := by simpa only [Client.box,weight_word] using h.mass

private lemma mark_word {K : Kit} {A : Tokens} {m n : Marker}
    (h : K.Marked A m) (k : K.Marked A n) (e : m.slots = n.slots) :
    m.word = n.word := by
  have card (t : Marker) : t.word.card = t.slots.card :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Token.slot h)
  have c : m.word.card = n.word.card := by rw [card,card,e]
  by_cases u : m.word ⊆ n.word
  · exact Finset.eq_of_subset_of_card_le u c.ge
  by_cases v : n.word ⊆ m.word
  · exact (Finset.eq_of_subset_of_card_le v c.le).symm
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp u
  obtain ⟨y,hy,hy'⟩ := Finset.not_subset.mp v
  exact (lt_asymm (h.before y (Finset.mem_sdiff.mpr ⟨k.subset hy,hy'⟩) x hx)
    (k.before x (Finset.mem_sdiff.mpr ⟨h.subset hx,hx'⟩) y hy)).elim

variable {b : Batch M.N}

private lemma mark_fee (r : PIT.Station I) (m : I → Marker) (i)
    (h : ∀ j, (r.K i).Marked (word ((b i).term j)) (m i))
    (slot : (m i).slots = r.F.slots)
    {n : (b i).idx → Marker} (k : ∀ j,
      (r.K i).Marked (word ((b i).term j)) (n j) ∧ (n j).slots = r.F.slots) :
    weight M b i * r.unit m i =
      ∑ j, (M.bench i).rank ((b i).term j).aux * (r.s i).unit (n j) := by
  rw [weight, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Station.unit,Scale.unit,mark_word (h j) (k j).1 (slot.trans (k j).2.symm)]

lemma amount {y} (h : Moment r b x y m c) : AudienceMass r b c := by
  intro m' mark
  refine h.mass.congr' ?_
  filter_upwards [h.deck,mark] with i d g
  exact (mark_fee r m i (fun j => (d.1 j).2.1) d.2.1
    (fun j => ⟨g.1 j,g.2.1.1⟩)).trans
      (mark_fee r m' i g.1 g.2.1.1 (fun j => ⟨g.1 j,g.2.1.1⟩)).symm

private lemma Audience.marker (h : Audience r x b) (pin : ∃ m, Pinned r m) :
    ∃ m, Pinned r m ∧ ∀ᶠ i in r.U.f, ∀ j, (r.K i).Marked (word ((b i).term j)) (m i) := by
  rcases (show (∀ᶠ i in r.U.f, IsEmpty (b i).idx) ∨ (∀ᶠ i in r.U.f, Nonempty (b i).idx)
    from Ultrafilter.eventually_or.mp (.of_forall fun i => isEmpty_or_nonempty _)) with e|n
  · obtain ⟨m,P⟩ := pin
    exact ⟨m,P,e.mono fun _ hi j => (hi.false j).elim⟩
  obtain ⟨m,g⟩ := h.2
  have sub : ∀ᶠ i in r.U.f, (m i).word ⊆ b.use i := by
    filter_upwards [n,g] with i ⟨j⟩ gi
    exact (gi.1 j).subset.trans (Batch.subset_use ..)
  exact ⟨m,⟨g.mono fun _ k => k.2.1.1,g.mono fun _ k => k.2.2,
    h.1.allowed.mono sub,h.1.spare.mono sub⟩,g.mono fun _ k => k.1⟩

lemma Audience.moment (h : Audience r x b) (pin : ∃ m, Pinned r m) (pad : 0 ≤ r.pad) :
    ∃ m y c, Pinned r m ∧ Moment r b x y m c ∧ Approaches r.U r.F y x ∧ 0 ≤ c := by
  obtain ⟨m,P,hmark⟩ := h.marker pin
  obtain ⟨y,n,e⟩ := h.1.width
  obtain ⟨t,bound⟩ := h.1.markers
  let f := fun i => weight M b i * r.unit m i
  have range : ∀ᶠ i in r.U.f, f i ∈ Set.Icc 0 t := by
    filter_upwards [bound,hmark,P.slot] with i ⟨m',hm,k⟩ g s
    exact ⟨mul_nonneg (weight_nonneg ..) ((r.s i).unit_pos _).le,
      (mark_fee r m i g s (fun j => ⟨(hm j).1,(hm j).2.1⟩)).le.trans k⟩
  obtain ⟨c,hc,lim⟩ := (isCompact_Icc (a := 0) (b := t)).ultrafilter_le_nhds
    (r.U.ultra.map f) (le_principal_iff.mpr range)
  have app : Approaches r.U r.F y x := n.to_approach rfl
  refine ⟨m,y,c,P,⟨.from_approach app pad,?_,h.1.allowed,h.1.spare,lim⟩,app,hc.1⟩
  filter_upwards [e,hmark,P.slot,P.gate] with i k g s j
  exact ⟨fun a => ⟨(k a).1,g a,(k a).2⟩,s,j⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
