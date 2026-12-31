module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Poster
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# X postings

The unary notice has a standard context to its left, giving visibility
in the unary reader. Collect the unstamped token locker.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Rees Filter Topology
open scoped Ac

set_option autoImplicit false

variable {r : Roster} {I : Type} {S : Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {U : Lamps B}
  {w : Kiosk B}
  {o : Opera x y v U w}

namespace Poster

variable (o) (p : Poster x w)

abbrev seed := p.s.grain.sheet (0 : x.P.Yaw)

abbrev lobby : Context B x.P.Yaw :=
  ⟨w.left,p.seed⟩

abbrev seedRank := PIT.rank B x.wharf.st.U p.s.grain.box

def boxOffice (i : I) :=
  p.s.grain.box.use i ∪ p.q.val.box.use i

lemma paid (q : x.edict.Packet) :
    PIT.Parcel B x.wharf.st x.wharf.roles q.val := q.ok.toParcel

include o

lemma kernel :
    PIT.Parcel B x.wharf.st w.hedge.roles p.seed := by
  apply (congrArg (fun z => PIT.Parcel B z w.hedge.roles p.seed) o.ready.yard).mp
  exact (o.ready.pred _ p.s.grown).parcel 0

lemma ok : p.lobby.OK x.wharf.st :=
  ⟨o.ready.left.1,(p.kernel o).free,
    o.ready.left.2 _ (p.kernel o).allowed (p.kernel o).usage.spare⟩

lemma use : p.lobby.Use x.wharf.st p.q.val.box.use := by
  have h := o.ready.seed_role
  have g := o.left.roles
  rw [o.left.uf] at h g
  exact ⟨roles_apart (p.kernel o).usage (paid p.q).usage
    ((h.and g).mono fun _ a => a.1.mono_right a.2),
    o.ready.left.2 _ (paid p.q).allowed (paid p.q).usage.spare⟩

lemma unary : Marked x.wharf.st w.left.mark p.notice :=
  (p.ok o).marked_mul (paid p.q) (p.use o)

lemma lit : Lit x.wharf.st x.edict.head p.notice := by
  refine ⟨⟨_,p.unary o⟩,?_⟩
  change x.edict.head.live p.width p.notice.tag.yaw
  rw [p.yaw]
  exact o.live p.white

lemma revenue :
    HasMass x.wharf.st w.left.mark p.notice.box p.seedRank := by
  have h := (p.ok o).hasMass.mul (paid p.q)
  have e : PIT.rank B x.wharf.st.U p.q.val.box = 1 := p.one
  rw [e,mul_one] at h
  exact h

lemma reserve :
    Usage x.wharf.st.U x.wharf.st.K x.F (fun _ => Set.univ) p.boxOffice :=
  (p.kernel o).free.usage.union (paid p.q).free.usage

lemma contains :
    ∀ᶠ i in x.wharf.st.U.f, p.notice.box.use i ⊆ w.left.text i ∪ p.boxOffice i := by
  have x₀ := (o.ready.left.1.marked (D := x.P.Yaw)).clean.use_mul (p.kernel o).clean
  have x₁ := (p.ok o).marked.clean.use_mul (paid p.q).clean
  change ∀ᶠ i in x.wharf.st.U.f, p.lobby.sheet.box.use i ⊆ w.left.batch.use i ∪ p.seed.box.use i at x₀
  rw [Stamp.use] at x₀
  filter_upwards [x₀,x₁] with i a b
  rw [boxOffice, ← Finset.union_assoc]
  exact b.trans (Finset.union_subset_union a (by rfl))

end Poster

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
