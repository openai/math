module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Stock

/-!
# Decks supply lane ingredients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open Filter

variable {I : Type} {U : UFrame I} {F : Face}

namespace Deck

variable {D : Deck U} {a : Card U}

theorem tokens_iff {i} {t} : t ∈ (D.kit i).tokens ↔ ∃ a ∈ D, (a.lane i).Listed t := by
  simp [kit,tray,Tray.tokens_iff,Card.lane]

theorem has (s : D.Covers F) (ha : a ∈ D) (i) : (D.kit i).Has F (a.lane i) :=
  ⟨fun _ t => tokens_iff.mpr ⟨_,ha,Lane.listed t⟩,s _ ha⟩

theorem lowMarks (D : Deck U) (i) : (D.kit i).LowMarks := by
  intro addr s k r t j hj
  obtain ⟨a,ha,l⟩ := tokens_iff.mp t
  apply tokens_iff.mpr
  refine ⟨_,ha,⟨l.n,l.name,l.batch,l.role,l.slot,(fun h => by cases h),
    (fun h => by cases h), ?_⟩⟩
  rintro _ _ ⟨⟩
  exact ⟨(l.mark rfl).1, hj.trans_eq l.n⟩

namespace Valid

theorem growing (v : D.Valid) (ha : a ∈ D) : Growing U a.lane :=
  (v.tempo _ ha).design.tendsto

theorem inflating (v : D.Valid) : Inflating U D.kit := by
  intro k
  have h : ∀ᶠ i in U.f, ∀ a ∈ D, k ≤ (a.lane i).n :=
    (eventually_all_finset D).mpr fun _ ha => (v.growing ha).eventually (eventually_ge_atTop k)
  filter_upwards [h] with _ h t ht
  obtain ⟨_,a,l⟩ := tokens_iff.mp ht
  rw [l.n]; exact h _ a

theorem key (v : D.Valid) (ha : a ∈ D) {i} {addr : Addr}
    (e : addr.lane = (a.lane i).name) (n : addr.n = (a.lane i).n) :
    (D.kit i).key addr =
      speedKey (toLex ((a.ticket i).zoom,toLex ((a.ticket i).draft.n,addr.batch))) := by
  change speedKey (toLex ((D.tray i).zoom addr.lane,toLex (addr.n,addr.batch))) = _
  rw [show addr.lane = a.name from e,Tray.zoom,v.lookup i ha,n]
  rfl

theorem listed_key (v : D.Valid) (ha : a ∈ D) {i t} (l : (a.lane i).Listed t) :
    (D.kit i).key t.addr =
      speedKey (toLex ((a.ticket i).zoom,toLex ((a.ticket i).draft.n,t.addr.batch))) :=
  v.key ha l.name l.n

private theorem lex_le {α β : Type*} [LinearOrder α] [LinearOrder β]
    {x x' : α} {y y' : β} (h : x ≤ x') (k : y ≤ y') :
    toLex (x,y) ≤ toLex (x',y') :=
  Prod.Lex.toLex_le_toLex.mpr ((lt_or_eq_of_le h).imp_right fun e => ⟨e,k⟩)

private theorem lex_lt {α β : Type*} [LinearOrder α] [LinearOrder β]
    {x x' : α} {y y' : β} (h : x ≤ x') (k : y < y') :
    toLex (x,y) < toLex (x',y') :=
  Prod.Lex.toLex_lt_toLex.mpr ((lt_or_eq_of_le h).imp_right fun e => ⟨e,k⟩)

theorem opening (v : D.Valid) (c : D.Covers F) (n : D.Nonempty) :
    Opening U D.kit F D.first.lane := by
  have ha := v.first_mem n
  refine ⟨v.growing ha,v.focus.mono fun i f => ⟨D.has c ha _,?_⟩⟩
  intro t ht r _
  obtain ⟨_,b,l⟩ := tokens_iff.mp ht
  rw [v.listed_key b l,v.key ha rfl rfl]
  have p := (f.cmp ha b).mp (v.first_le b)
  exact speedKey.monotone (lex_le p.2.1 (lex_le p.1 (Nat.zero_le _)))

theorem leading (v : D.Valid) (c : D.Covers F) (ha : a ∈ D)
    (e : D.last.tempo ≤ a.tempo) :
    Leading U D.kit F a.lane := by
  have hb := v.last_mem ⟨_,ha⟩
  have t := (v.tempo _ hb).antisymm (v.tempo _ ha) e (v.le_last ha).1
  refine ⟨v.growing ha,?_⟩
  filter_upwards [v.focus] with i f
  have cmp (b) (bD : b ∈ D) : (b.ticket i).draft.n ≤ (a.ticket i).draft.n ∧
      (b.ticket i).zoom ≤ (a.ticket i).zoom := by
    have w := (f.cmp bD hb).mp (v.le_last bD)
    simpa [Card.ticket,t] using And.intro w.1 w.2.1
  refine ⟨D.has c ha _,?_,?_⟩
  · intro t tK
    obtain ⟨_,b,l⟩ := tokens_iff.mp tK
    rw [l.n]
    exact (cmp _ b).1
  · intro t tK s sL p
    obtain ⟨_,b,l⟩ := tokens_iff.mp tK
    rw [Kit.score,Kit.score,v.listed_key b l,v.listed_key ha (Lane.listed sL)]
    have w := cmp _ b
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (speedKey.strictMono (lex_lt w.2 (lex_lt w.1 p))))

open Finset in
theorem pool (v : D.Valid) :
    ∀ᶠ i in U.f, ∀ a ∈ D, ∀ m, (a.lane i).n ≤ m → a.lane i ∈ Lane.pool m := by
  refine (eventually_all_finset D).mpr fun a ha => ?_
  have s : ∀ᶠ i in U.f, ∀ c ∈ a.shape, max c.1 c.2 ≤ (a.lane i).n :=
    (eventually_all_finset _).mpr fun _ _ => (v.growing ha).eventually (eventually_ge_atTop _)
  filter_upwards [s,(v.growing ha).eventually (eventually_ge_atTop a.name)] with i h k m p
  exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le p),
    mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (k.trans p)),
      mem_image.mpr ⟨a.shape,mem_powerset.mpr (fun c t => by
        obtain ⟨x,y⟩ := max_le_iff.mp ((h c t).trans p)
        simpa using And.intro x y), rfl⟩⟩⟩

theorem heading (v : D.Valid) (c : D.Covers F) (n : D.Nonempty) :
    Heading U D.kit F D.last.lane := by
  have ha := v.last_mem n
  have g := v.leading c ha le_rfl
  refine ⟨g.1,?_⟩
  filter_upwards [g.2,v.pool] with i h p
  refine ⟨h,fun t tK => ?_⟩
  obtain ⟨_,b,l⟩ := tokens_iff.mp tK
  have w := h.le _ tK
  rw [l.n] at w
  exact ⟨_,p _ b _ w,(v.le_last b).2,l.mem⟩

theorem wellStocked (v : D.Valid) (c : D.Covers F) (n : D.Nonempty) :
    WellStocked U D.kit F :=
  ⟨v.inflating,Eventually.of_forall (D.lowMarks),⟨_,v.heading c n⟩,⟨_,v.opening c n⟩⟩

end Valid
end Deck
end OAI.NumberTheory.Langlands.LatticeModifications.Supply
