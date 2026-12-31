module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Station.Retune
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Marks

/-!
Focused sticker: all tokens on marker lane.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo


open PIT Supply Filter

variable {I : Type}

structure Sticker.Focal (a : Sticker I) (p : PIT.Station I) : Prop
    extends a.Lit p where
  same : ∀ᶠ i in p.U.f, ∀ t ∈ a.bag i, t.addr = (a.mark i).addr ∨
    (t.addr.lane = (a.mark i).addr.lane ∧ p.batch ≤ t.addr.batch)

lemma Sticker.Focal.onSlots {a : Sticker I} {p}
    (h : a.Focal p) (k : p.Slotted) (S) : (a.onSlots S).Focal (p.onSlots S) where
  toLit := h.toLit.onSlots k S
  same := h.same.mono fun _ hi t ht => hi t (Slots.subset _ _ ht)


private lemma strip (A : Tokens) (m : Marker) :
    ∃ B : Tokens, B ⊆ A ∧ Tokens.Steps (B \ m.word) ∧
      (m.word ⊆ A → m.word ⊆ B) ∧
      (A.Plain → B.width = A.width) := by
  classical
  refine ⟨A.filter fun t => t ∈ m.word ∨ ∃ k, t.kind = .step k, Finset.filter_subset _ _, ?_,
    fun h _ t => Finset.mem_filter.mpr ⟨h t,.inl t⟩, ?_⟩
  · intro t h
    obtain ⟨ht,hm⟩ := Finset.mem_sdiff.mp h
    exact (Finset.mem_filter.mp ht).2.resolve_left hm
  intro h
  funext c
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro t ht hn
  cases e : t.kind with
  | dust => exact (h t ht _ e).elim
  | mark => simp [Token.width,e]
  | step => exact (hn (Finset.mem_filter.mpr ⟨ht,.inr ⟨_,e⟩⟩)).elim

/-- A marked ticket needn't itself be focused: we can buy a focused sticker
at the same stamp, even at the same year-by-year widths. -/
lemma ammo_exact {p : PIT.Station I} (r : p.Retune) (t : p.trim = RoleSpare p.U)
    {x A m} (a : Mark p x A m) (hi : ∀ᶠ i in p.U.f, (m i).low = false) :
    ∃ B, Sticker.Focal ⟨B,m,x⟩ p ∧
      (∀ᶠ i in p.U.f, ∀ t ∈ B i, t.addr = (m i).addr) ∧
      ∀ᶠ i in p.U.f, (B i).width = (A i).width := by
  obtain ⟨D,d,w⟩ := r.replace a
  choose B b s sub e using fun i => strip (D i) (m i)
  have tr : p.trim B := r.trim D B d.trim (.of_forall fun i _ h => ⟨_,b i h,rfl⟩)
  have u : ∀ᶠ i in p.U.f, (B i).width = (D i).width := d.plain.mono e
  have wd : Near p (fun i => (B i).width) x := by
    refine ⟨d.width.supports, ?_, ?_, ?_⟩
    · filter_upwards [u,d.width.current] with _ hu h; rwa [hu]
    · filter_upwards [u,d.width.le] with _ hu h; rwa [hu]
    intro c ε h
    filter_upwards [u,d.width.upper c ε h] with _ hu h'; rwa [hu]
  have g : Mark p x B m := {
    white := d.white
    width := wd
    allowed := ⟨d.allowed.valid.mono fun i h => (b i).trans h,
      d.allowed.fits.mono fun i h => h.mono (b i)⟩
    marked := d.marked.mono fun i h => ⟨h.1.mono (b i) (sub i h.1.subset), h.2⟩
    gate := d.gate
    trim := tr
  }
  have hm : ∀ᶠ i in p.U.f, (m i).For p.F := by
    filter_upwards [a.allowed.fits, a.marked, hi] with _ f h z
    exact ⟨h.2, z, f.mono h.1.subset⟩
  have ex : ∀ᶠ i in p.U.f, ∀ t ∈ B i, t.addr = (m i).addr :=
    w.mono fun i h t ht => h.1 t (b i ht)
  refine ⟨B, {
    toMark := g
    plain := d.plain.mono fun i h => h.mono (b i)
    forMark := hm
    strip := .of_forall s
    roleSpare := t ▸ tr
    same := ex.mono fun _ h t ht => Or.inl (h t ht)
  }, ex, ?_⟩
  filter_upwards [u,w] with _ h k
  exact h.trans k.2

lemma ammo {p : PIT.Station I} (r : p.Retune) (t : p.trim = RoleSpare p.U)
    {x A m} (a : Mark p x A m) (hi : ∀ᶠ i in p.U.f, (m i).low = false) :
    ∃ B, Sticker.Focal ⟨B,m,x⟩ p ∧ ∀ᶠ i in p.U.f, (B i).width = (A i).width := by
  obtain ⟨B,h,_,w⟩ := ammo_exact r t a hi
  exact ⟨B,h,w⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
