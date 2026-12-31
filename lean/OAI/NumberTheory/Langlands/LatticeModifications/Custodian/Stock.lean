module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Sleeve
public import OAI.NumberTheory.Langlands.LatticeModifications.CubeIssue
import OAI.NumberTheory.Langlands.RotorKit
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Star
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Offer

/-!
# Stock and command
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter Mirror Epic
open scoped Ac

section year
variable {g : Gear} {L : Shelf g.c}
  {Y F : g.N} {S T : g.c.Cut (Y ⊗ₒ F)} {x y : Spigot Y}

attribute [local instance] semiRotorKit

lemma Stock.checked (r : Stock L) (h : g.c.Checked F S x) (hf : g.c.rank F = 1) :
    g.g.Star F S x := by
  obtain ⟨_, _, rfl, hp⟩ := h
  exact Gadget.star_of_rotor r.ranks (r.ready.floats hf) hp

lemma Stock.rated (r : Stock L) (h : g.c.Rated F S x) : g.g.Star F S x := by
  rcases h.2 with one | ⟨E, he, he'⟩
  · exact r.checked one h.1
  · refine Gadget.Star.drop he (r.ready.floats h.1) (r.checked he' ?_)
    rw [g.c.isRank.tensor, h.1, he, mul_one]

lemma Stock.star (r : Stock L) (h : Tenant L F T x) : g.g.Star F T x :=
  r.rated h.rated

lemma Tenant.command (h : Tenant L F T x) (k : Tenant L F S y) (hle : S ≤ T) :
    Command L x y :=
  ⟨F, T, h, k.dives.grow hle⟩

lemma Command.beats (c : Command L x y) (r : Stock L) : g.c.Beats x y := by
  obtain ⟨F, T, h, k⟩ := c
  exact (r.star h).beats _ k

end year

lemma selectAE {I : Type*} {l : Filter I} {β : I → Type*} (z : ∀ i, β i)
    {p : ∀ i, β i → Prop} (h : ∀ᶠ i in l, ∃ b, p i b) :
    ∃ f : ∀ i, β i, ∀ᶠ i in l, p i (f i) := by
  classical
  exact ⟨fun i => if h : ∃ b, p i b then h.choose else z i,
    h.mono fun i k => by simp only [dite_eq_left k]; exact k.choose_spec⟩

variable {I : Type} {U : UFrame I} {g : I → Gear} {L : Shelves g}
    {Y F : Wire g} {T : Plate g (pair Y F)}

abbrev Lease (U : UFrame I) (L : Shelves g) (T : Plate g (pair Y F)) (x : Move Y) :=
  ∀ᶠ i in U.f, Tenant (L i) (F i) (T i) (x i)

lemma issueAE (s : ∀ᶠ i in U.f, Stock (L i))
    (hf : Light U F) (ht : ∀ᶠ i in U.f, (L i).sal (T i)) :
    ∃ x, Lease U L T x := by
  apply selectAE (fun i => ⟨Y i, 0⟩)
  filter_upwards [s, hf, ht] with i r e sal using Shop.issue r.ready e sal

namespace Lease

variable {x y : Move Y} (h : Lease U L T x)
include h

lemma light : Light U F :=
  h.mono fun _ a => a.rank

lemma rank : ∀ᶠ i in U.f, (g i).c.rank (x i).carrier = 1 :=
  h.mono fun _ a => a.dives.rank

lemma sal : ∀ᶠ i in U.f, (L i).sal (T i) :=
  h.mono fun _ a => a.sal


lemma star (s : ∀ᶠ i in U.f, Stock (L i)) :
    ∀ᶠ i in U.f, (g i).g.Star (F i) (T i) (x i) := by
  filter_upwards [h, s] with i t r using r.star t

lemma command {S} (k : Lease U L (Y := Y) (F := F) S y) (le : ∀ᶠ i in U.f, S i ≤ T i) :
    ∀ᶠ i in U.f, Command (L i) (x i) (y i) := by
  filter_upwards [h, k, le] with i t s l using t.command s l

end Lease

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
