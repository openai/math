module

public import OAI.NumberTheory.Langlands.LatticeModifications.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.RateSchedule
public import OAI.NumberTheory.Langlands.LatticeModifications.Fuel.Boost
import OAI.NumberTheory.Langlands.LatticeModifications.BookMap

/-!
# Enlarging a station on a tray

Keep the original horizontal agenda solution `m`. *Also* solve on a
larger tray; we'll cook literal syntax there. Some backwards compatibility
properties (before sewing).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen

open Supply Vacuum Filter Costume Dust
open scoped Ac

set_option autoImplicit false

variable {I : Type} {U : UFrame I} {T : Theme I}
  {A : T.Patch} {m n : T.Records} {d D : Deck U}

/-- The roles of two agendas on the same tray time. -/
structure Board (d D : Deck U) (A : T.Patch) (m n : T.Records) : Prop where
  valid : D.Valid
  smaller : d.Valid
  sub : d ⊆ D
  little : A.OK d m
  big : A.OK D n
  agree : Theme.Agree d m n

open scoped Classical in
theorem board [Theme.GrowLaw]
    (v : D.Valid) (s : d ⊆ D) (e : d.Nonempty)
    (can : Agenda.Can A.agenda D) (ok : A.OK d m) :
    ∃ n, Board d D A m n := by
  obtain ⟨n,k,h⟩ := Theme.GrowLaw.extend (A := A) v (e.mono s) can {(d,m)}
    (by
      intro x hx
      obtain rfl := Finset.mem_singleton.mp hx
      exact ⟨s,e,ok.toOK⟩)
    (by
      intro x hx y hy _
      obtain rfl := Finset.mem_singleton.mp hx
      obtain rfl := Finset.mem_singleton.mp hy
      exact (Theme.agree_equivalence _).refl m)
  exact ⟨n,v,v.sub s,s,ok,k,h (d,m) (Finset.mem_singleton_self _)⟩

namespace Board

theorem records (b : Board d D A m n) :
    ∀ᶠ i in U.f, (m i).tray = d.tray i ∧ (n i).tray = D.tray i ∧
      (m i).Sound ∧ (n i).Sound ∧ (n i).Enlarges (m i) := by
  filter_upwards [b.little.tray,b.big.tray,b.little.sound b.smaller,b.big.sound b.valid,
    b.little.enlarges b.big b.sub b.agree] with _ a b c d e using ⟨a,b,c,d,e⟩

section
variable {L : Type} [Fintype L] {c : ClockData L}
  {r : I → Schedule c} {q : Fuel}

theorem regulator (b : Board d D A m n) (fuel : A.Fueled U q r) :
    ∀ᶠ i in U.f, ∀ t ∈ (m i).tray.kit.tokens,
      (m i).scale.factor t = (q.regulator (r i) (D.tray i)).factor t := by
  filter_upwards [b.little.tray,b.little.scale,fuel.mono b.valid b.sub,fuel] with i e l h a t ht
  have : t ∈ (d.tray i).kit.tokens := e ▸ ht
  rw [← a]
  exact (l _ this).trans (h _ this)

theorem mark (b : Board d D A m n) (fuel : A.Fueled U q r) :
    ∀ᶠ i in U.f, ∀ t ∈ (m i).tray.kit.tokens, t.IsMark →
      (m i).scale.factor t = (q.rates (r i) (D.tray i)).scale.factor t := by
  filter_upwards [b.regulator fuel] with _ h _ ht mk
  exact (h _ ht).trans (ite_eq_left mk)
end

variable {K : Ac.{0}} [Tensor K] {E : Costumer K}
  {x : Yearly E T} {w : ∀ i, Weave (x i).B.N Badge}

theorem legacy [ChartKit]
    (b : Board d D A m n) (ready : ∀ i, (x i).Ready)
    (same : ∀ᶠ i in U.f, Weave.Same (d.tray i).badges ((x i).weave (n i)) (w i)) :
    ∀ᶠ i in U.f, ((x i).book (m i)).Valid (m i).tray.kit.tokens ∧
      Book.Agrees (m i).tray.kit.tokens ((x i).book (m i)) ((m i).tray.weaveBook (w i)) := by
  filter_upwards [b.records,same] with i h s
  obtain ⟨e,_,ms,ns,l⟩ := h
  have k := ChartKit.law ((x i).chart (m i)) (m i).tray.badges
  have a := k.agrees ((ready i).agrees ms ns l)
  rw [← e] at s
  exact ⟨ChartKit.weaveBook ms.names ((ready i).valid _ ms).signed,
    (Tray.weaveBook_agrees ms.names (Finset.Subset.refl _) a).trans
      (Tray.weaveBook_agrees ms.names (Finset.Subset.refl _) s)⟩

end Board

end OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen
