module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Casting
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Casting within inventory

A ready test visits sheets with full credentials even when its
normalizer is set aside. A sees-test is for issuance at the badge
marker; the credentials and badge also hold without the live
condition of seeing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply

variable {I D ι : Type} {M : Machine I} {s : Station I} {r : Roles I}

namespace Term

theorem sheet_use (t : Term I D) :
    (t.sheet M).box.use = t.text := Batch.use_word ..

theorem OK.packParcel {t : Term I D} (a : t.OK s r) :
    Parcel M s r (t.sheet M) where
  approaches := a.approaches
  allowed := by rw [sheet_use]; exact a.usage.toAllowed
  term := by
    filter_upwards [a.width] with i w
    intro j
    change deg (word _) = deg (t.text i) ∧ _
    have e : word (((t.sheet M).box i).term j) = t.text i := word_of rfl
    rw [e]; exact ⟨rfl,w⟩
  usage := by rw [sheet_use]; exact a.usage
  bound := by
    refine ⟨1, .of_forall fun i => ?_⟩
    show weight M (Batch.word _ _) _ ≤ _
    rw [weight_word]
    simp

theorem OK.inLoom [AddCommGroup D] {t : Term I D} {e : Edict M D ι}
    (a : t.OK e.st e.roles) :
    e.loom.OK (t.sheet M) :=
  ⟨a.packParcel, trivial⟩

end Term

namespace TestCase

variable {x : TestCase M D} {A : I → Tokens}

theorem Ready.context (a : x.Ready s r) : x.ctx.OK s :=
  ⟨a.stamp,a.pre.packParcel.free,
    show s.Before (x.pre.sheet M).box.use _ from by
      rw [Term.sheet_use]; exact a.before⟩

theorem Ready.caster (a : x.Ready s r) : x.caster.OK s r where
  approaches := a.pre.approaches
  usage := a.usage.union a.pre.usage
  width := by
    filter_upwards [a.before.disjoint,a.pre.width] with i d w
    change ((x.stamp.mark i).word ∪ x.pre.text i).width = _
    change Disjoint _ ((x.stamp.mark i).word) at d
    rw [Tokens.width_union d.symm, Marker.width, zero_add]
    exact w

theorem caster_apart (h : x.ctx.Use s A) :
    apartFrom s x.caster.text A := by
  have e : x.ctx.pre.box.use = x.pre.text := Term.sheet_use _
  filter_upwards [h.1,h.2.disjoint] with i d f
  rw [e] at d
  exact Finset.disjoint_union_left.mpr ⟨f.symm,d⟩

variable [AddCommGroup D]
variable {p : Sheet M.N D}

theorem Ready.parcel (a : x.Ready s r)
    (b : Parcel M s r p) (u : x.ctx.Use s p.box.use) :
    Parcel M s r (x.caster.sheet M * p) :=
  a.caster.packParcel.mul b (by
    unfold PIT.Fresh
    rw [Term.sheet_use]; exact caster_apart u)

theorem Ready.badge (a : x.Ready s r) (b : Parcel M s r p)
    (u : x.ctx.Use s p.box.use) :
    Badge s (x.caster.sheet M * p).box x.stamp.mark := by
  filter_upwards [(a.context.marked_mul b u).badge,a.before.disjoint] with i bd fr
  refine ⟨?_,bd.2⟩
  rintro ⟨_,k⟩
  change (s.K i).Marked
    (undeg (deg (x.stamp.text i ∪ x.pre.text i) + ((p.box i).term k).g)) _
  rw [deg_union fr.symm]
  exact bd.1 (((),()),k)

variable {e : Edict M D ι}

theorem Sees.ctxLive (v : x.Sees e p) :
    e.head.Live (x.ctx.sheet * p).tag := by
  have t : x.ctx.sheet.tag = x.pre.tag := zero_add _
  rw [Sheet.mul_tag,t]; exact v.live

theorem Sees.lit (v : x.Sees e p) (a : x.Ready e.st e.roles) :
    Lit e.st e.head (x.ctx.sheet * p) :=
  a.context.lit v.ok.toParcel v.useCtx v.ctxLive

theorem Sees.loom (v : x.Sees e p) (a : x.Ready e.st e.roles) :
    e.loom.OK (x.caster.sheet M * p) :=
  ⟨a.parcel v.ok.toParcel v.useCtx, trivial⟩

theorem Sees.markedFee (v : x.Sees e p) (a : x.Ready e.st e.roles) :
    MarkedFee e.st e.head (x.caster.sheet M * p) :=
  ⟨(v.loom a).toParcel.free, v.live, _, a.badge v.ok.toParcel v.useCtx⟩

end TestCase

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
