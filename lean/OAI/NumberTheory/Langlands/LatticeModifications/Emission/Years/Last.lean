module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Proud
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Passport.Carry
import OAI.NumberTheory.Langlands.LatticeModifications.Scope

/-!
# Nominality on an expanded deck
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open Supply Travel _root_.CategoryTheory

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {D : Depot K}
variable {I : Type} {S : Theme I} {U : UFrame I}
variable {x : Years K S} {p : x.Buttons} {s : ℕ → ℕ}
variable {A B : S.Patch} {F g : Face} {i : S.Pad U}
variable {ν : Type} {slope : (g → ℝ) →ₗ[ℝ] (ν → ℝ)}

omit [Serre.Available] in
lemma takes_pad (lo : g ⊆ i.pal) (hi : i.pal ⊆ F) (valid : i.tempo.Valid)
    (ok : A.OK {i.card} i.data) :
    A.Apt g F i where
  pal := ⟨lo,hi⟩
  valid := Deck.valid_singleton _ valid
  time := by
    intro a ha
    obtain rfl : a = i.card := Finset.mem_singleton.mp ha
    exact valid
  small := by
    intro a ha
    obtain rfl : a = i.card := Finset.mem_singleton.mp ha
    exact ⟨i.pal,⟨lo,hi⟩,le_rfl,rfl⟩
  top := ⟨_, Finset.mem_singleton_self _, rfl⟩
  works := ok

/-- The venue instantiated on a deck has the same nominality as the singleton
at its last card. -/
lemma Dawn.last_nominal (l : D.BasicLaw) (h : x.Dawn U p s A F)
    (ne : g.Nonempty)
    (hn : ∀ j : S.Pad U, A.Apt g F j → (D.hub x g j).P.Nominal slope)
    {d : Deck U} {m} (hd : d.Under F) (ok : A.OK d m) (cv : d.Covers g) :
    (D.Venue U x g m).P.Nominal slope := by
  let a := d.last
  have ha := hd.valid.last_mem hd.nonempty
  have sub := Finset.singleton_subset_iff.mpr ha
  have he := hd.subset sub (Finset.singleton_nonempty _)
  let n := A.write {a} m.plan
  let j : S.Pad U := ⟨a.shape, a.tempo, a.name, n⟩
  have on : A.OK {a} n := Theme.Patch.write_ok (ok.toOK.sub hd.valid sub)
  have hj : A.Apt g F j :=
    takes_pad (cv _ ha) (hd.sub _ ha) (hd.valid.tempo _ ha) on
  have age := h.age hd ok ne cv
  have before := h.age he on ne (fun b t => cv _ (sub t))
  have ag : Theme.Agree {a} n m :=
    (Theme.agree_equivalence {a}).refl m
  have incl : x.Incl U p s g n m 1 :=
    ⟨before.grown, age.grown,
      on.augments ok hd.valid le_rfl rfl sub ag one_pos
        (.of_factors (h.flux he hd sub))⟩
  have := l.base.incl_iso incl before age sub
    ⟨_, Finset.mem_singleton_self _, fun c t => ((hd.valid.last_spec hd.nonempty).1.2 c t).1⟩
  exact (l.base.incl incl).inv.carry_nominal (l.base.bench age.grown)
    (l.base.bench before.grown) (hn j hj)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
