module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Station.Fork
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
Splitting an exact seed into the two slots of a fork.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply PIT
open scoped Ac Topology

namespace Hold

variable {I D : Type} {M : Machine I}

abbrev Pace (Z : Station I) (p : Battery M) (a : ℝ) :=
  Tendsto (fun i => (M.bench i).rank (p i)) Z.U.f (𝓝 a)

structure Nest (Z : Station I) (r : Roles I) (g : Grain M.N) (a : ℝ) : Prop where
  usage : Usage Z.U Z.K Z.F r g.w
  years : ∀ᶠ i in Z.U.f, g.year i = g.width
  supports : Z.F.supports g.width
  pace : Pace Z g.aux a

namespace Nest
variable {Z : Station I} {r : Roles I} {g : Grain M.N} {a : ℝ} (n : Nest Z r g a)
include n

lemma grown (H : Hedge M) (e : H.st = Z) (t : H.roles = r) : H.Grown g := by
  subst Z r
  exact ⟨n.usage, (Approaches.const n.supports).congr (n.years.mono fun _ e => e.symm), bounded_above n.pace⟩

lemma parcel (d : D) : Parcel M Z r (g.sheet d) :=
  (n.grown {st := Z, roles := r, region := fun _ => ⊥} rfl rfl).parcel d

lemma marked [AddCommGroup D] {t : Stamp M} (p : t.Final Z) (d : D) :
    Marked Z t.mark (t.sheet D * g.sheet d) := by
  have v := n.parcel d
  have b : Z.Before (g.sheet d).box.use t.text := p.2 _ v.allowed v.usage.spare
  refine p.1.marked.mul v ?_ b
  change ∀ᶠ i in Z.U.f, Disjoint (t.batch.use i) _
  rw [t.use]
  exact b.disjoint.mono fun _ d => d.symm

lemma rankEq : rank M Z.U g.box = a :=
  tendsto_nhds_unique (n.parcel ()).tends (n.pace.congr' (.of_forall fun i => (g.weight_box i).symm))

lemma hasMass {t : Stamp M} (p : t.Normal Z) :
    HasMass Z t.mark (t.batch.mul g.box) a := by
  rw [← n.rankEq, ← one_mul (rank _ _ _)]
  have h := HasMass.mul p.hasMass (n.parcel ())
  exact h

end Nest

def parting (X : Station I) (p : Battery M) (x : Col → ℚ) (g : Grain M.N) : Grain M.N :=
  ⟨fun i => (g.w i).onSlots X.F.slots, x, p⟩

variable {X Y Z : Station I} (h : X.Fork Y Z)
 {px py : Battery M} {x y : Col → ℚ} {r : Roles I} {a b : ℝ} {g : Grain M.N}

include h

lemma parted (sx : X.F.supports x) (sy : Y.F.supports y)
    (u : Usage Z.U Z.K Z.F r g.w) (w : ∀ᶠ i in Z.U.f, g.year i = x + y)
    (pace : Pace X px a) :
    Nest X r (parting X px x g) a where
  usage := h.cut_usage u
  years := h.lower (w.mono fun _ e => h.graft.width sx sy e)
  supports := sx
  pace := pace

lemma twin (sx : X.F.supports x) (sy : Y.F.supports y)
    (u : Usage Z.U Z.K Z.F r g.w) (w : ∀ᶠ i in Z.U.f, g.year i = x + y)
    (p : Pace X px a) (q : Pace Y py b) :
    Nest X r (parting X px x g) a ∧
    Nest Y r (parting Y py y g) b ∧
    ∀ᶠ i in Z.U.f, deg (g.w i) =
      deg ((parting X px x g).w i) + deg ((parting Y py y g).w i) := by
  have l := parted h sx sy u w p
  rw [add_comm] at w
  have r := parted h.symm sy sx u w q
  refine ⟨l, r, ?_⟩
  filter_upwards[u.fits, h.apart l.usage.toAllowed r.usage.toAllowed] with i a d
  rw [← deg_union d]
  exact congrArg deg (h.graft.split a).symm

end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
