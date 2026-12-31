module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Court


/-!
# Raw packet saturation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable [Ready t] {α β ι ν : Type}
variable [Fintype α] [Fintype β] [Fintype ι]
variable {I : Type} {d : I → Deck t}

def part {β ν : Type} (c : β → Option ν) (l : Option ν) : Set β := {j | c j = l}

open Finset
variable (p : β → α → I → LProfile G) (c : β → Option ν)

/-- Distinct packets of pins do not cable to a common root. -/
def Distinct : Prop :=
  ∀ j j' k l l', c j = some l → c j' = some l' →
    p j k ≠ 0 → p j' k ≠ 0 → l = l'

private def ground (l : ν) :=
  zone {k | ∃ j, c j = some l ∧ p j k ≠ 0} (part c (some l))

variable (Rsvp : ν → Rule d (α ⊕ β))

abbrev solo (l : ν) :=
  fence p (part c none) ⊓ (fence p (part c (some l)) ⊓ Rsvp l)

variable [Fintype ν]

abbrev joint := wall p ⊓ univ.inf Rsvp

lemma joint_le (l : ν) : joint p Rsvp ≤ solo p c Rsvp l :=
  le_inf (inf_le_left.trans (fence_subset _ (Set.subset_univ _)))
    (le_inf (inf_le_left.trans (fence_subset _ (Set.subset_univ _)))
      (inf_le_right.trans (Finset.inf_le (mem_univ l))))

variable {p c Rsvp}
variable {i : I} {a : α ⊕ β → Layout} {s : α ⊕ β → Slat (d i) x}

omit [Ready t] [Arith.Compatible R] [Group G] [BorelSpace G] [IsTopologicalGroup G]
  [CompactSpace G] in
private lemma pile_cover (c : β → Option ν) (s : α ⊕ β → Slat (d i) x)
    (a : α ⊕ β → Layout) :
    pile s a Set.univ =
      pile s a (part c none) ⊔ univ.sup (fun l ↦ pile s a (part c (some l))) := by
  unfold pile loss
  set f := fun j ↦ (tiles s a j).kern (full a j)
  have m (S : Set β) := court_mono (a := a) (Set.subset_univ S)
  apply le_antisymm
  · apply Finset.sup_le
    rintro ⟨j|j,b⟩ _
    · exact le_sup_of_le_left (Finset.le_sup (mem_court.mpr trivial))
    · cases e : c j with
      | none => exact le_sup_of_le_left (Finset.le_sup (mem_court.mpr e))
      | some l =>
        exact le_sup_of_le_right (Finset.le_sup_of_le (mem_univ l) (Finset.le_sup (mem_court.mpr e)))
  · exact _root_.sup_le (Finset.sup_mono (m _))
      (Finset.sup_le fun _ _ ↦ Finset.sup_mono (m _))

lemma saturated [Nonempty ν] (h : Distinct p c)
    (os : ∀ l, (Rsvp l).On (zone ∅ (part c (some l))))
    (fit : Fits s a) (hx : x.Neutral) (g : Shield p a i (d i))
    (X : x.space.Cut)
    (l : ∀ j, X ≤ pile s a Set.univ ⊔ (solo p c Rsvp j).run i s) :
    X ≤ pile s a Set.univ ⊔ (joint p Rsvp).run i s := by
  have far (v w : ν) (n : v ≠ w) : ground p c v ⊆ (ground p c w)ᶜ := by
    rintro (k|j)
    · rintro ⟨j,e,ne⟩ ⟨j',e',ne'⟩
      exact n (h j j' k v w e e' ne ne')
    · rintro (e : c j = _) (e' : c j = _)
      exact n (Option.some.inj (e.symm.trans e'))
  have home (v : Option ν) : (fence (d := d) p (part c v)).On (zone Set.univ (part c v)) :=
    fence_zone p (fun _ _ _ _ ↦ trivial)
  have camp (v) : (fence (d := d) p (part c (some v))).On (ground p c v) :=
    fence_zone p (fun j e _ ne ↦ ⟨j,e,ne⟩)
  rw [pile_cover c] at l ⊢
  refine fit.wire.packetMeet
    (F := ground p c) (S := zone Set.univ (part c none))
    (k := fun v ↦ pile s a (part c (some v)))
    (r := fun v ↦ (fence p (part c (some v))).run i s)
    (solo := fun v ↦ (solo p c Rsvp v).run i s) (J := ⊤)
    univ_nonempty
    (g.pile_on fit (fun _ e _ ↦ e)) (home none i fit) (g.secure _ fit hx)
    (fun _ _ ↦ g.pile_on fit ?_)
    (fun _ _ _ _ ↦ far _ _)
    (fun _ _ ↦ g.pile_on fit (fun _ e _ ↦ e)) (fun _ _ ↦ camp _ i fit)
    (fun _ _ ↦ g.secure _ fit hx)
    fit.wire.top (fun _ _ ↦ fit.wire.top)
    (fun _ _ ↦ inf_le_left) (fun _ _ ↦ inf_le_right.trans inf_le_left)
    ?_ (fun _ _ ↦ l _) (le_sup_of_le_right le_top)
  · intro j e _ z
    change c j = _ at e z
    rw [e] at z; cases z
  · intro Y _ r
    have take (v : ν) (u : Rule d (α ⊕ β))
        (le : solo p c Rsvp v ≤ u)
        (support : ∀ j ≠ v, u.On (ground p c j)ᶜ) :
        Y ≤ u.run i s :=
      r v (mem_univ _) _ (le _ _) fun j _ n ↦ support j n i fit
    rw [joint, Rule.run_inf, Rule.run_infs, wall, le_inf_iff, fence_run, Finset.le_inf_iff]
    constructor
    · intro j _ k
      cases e : c j with
      | some v =>
        have l : Y ≤ (fence p (part c (some v))).run i s :=
          take v _ (inf_le_right.trans inf_le_left)
            (fun j n ↦ (camp v).mono (far v j n.symm))
        exact (fence_run ..).mp l j e k
      | none =>
        obtain ⟨v,hv⟩ : ∃ v, ∀ j ≠ v, Sum.inl k ∉ ground p c j := by
          by_cases e : ∃ v, Sum.inl k ∈ ground p c v
          · obtain ⟨v,k⟩ := e
            exact ⟨v,fun j n ↦ far v j n.symm k⟩
          · exact ⟨Classical.ofNonempty, fun j _ h ↦ e ⟨j,h⟩⟩
        refine take v _ (inf_le_left.trans ((fence_iff ..).mp le_rfl j e k))
          (fun j n ↦ Rule.On.cable ?_ (hv j n) _)
        intro z; change c _ = _ at z; rw [e] at z; cases z
    · intro v _
      refine take v _ (inf_le_right.trans inf_le_right)
        fun j n ↦ (os v).mono (Set.Subset.trans ?_ (far v j n.symm))
      rintro (_|_); exact False.elim; exact id

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
