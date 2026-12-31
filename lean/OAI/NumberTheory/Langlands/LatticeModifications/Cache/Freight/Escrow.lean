module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Germs.Tracking

/-! Escrow calculus on cuts -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}

section Generic
variable {C : Ac.{0}} [Abel C] {x y z : Germs l C}

abbrev Cuts (Z : Type) (x : Germs l C) := ∀ t, Z → Sb (x.obj t)

def Earn (p : Cuts Z x) (q : Cuts Z y) (i : x ≅ y) : Prop :=
  ∀ᶠ t in l, ∀ z, Mor.push (rep i.hom t) (p t z) = q t z

variable {p : Cuts Z x} {q : Cuts Z y} {r : Cuts Z z}
variable {i : x ≅ y} {j : y ≅ z}

theorem earn_iff {f} (h : Track i.hom f) :
    Earn p q i ↔ ∀ᶠ t in l, ∀ z, Mor.push (f t) (p t z) = q t z :=
  eventually_congr <| h.eventually.mono fun _ e => by rw [e]

namespace Earn

theorem trans (h : Earn p q i) (k : Earn q r j) : Earn p r (i ≪≫ j) := by
  rw [earn_iff ((track_rep i.hom).comp (track_rep j.hom))]
  filter_upwards [h, k] with t a b
  intro z
  exact (Mor.seq_push ..).trans ((congrArg _ (a z)).trans (b z))

theorem refl (p : Cuts Z x) : Earn p p (Iso.refl x) :=
  (earn_iff (Track.id _)).mpr (Eventually.of_forall fun _ _ => Mor.aid_push _)

theorem symm (h : Earn p q i) : Earn q p i.symm := by
  rw [earn_iff (track_rep i.inv)]
  filter_upwards [h, rep_hom_inv_id i] with t a b
  intro z
  rw [← a z, ← Mor.seq_push]
  change Mor.push (rep i.hom t ≫ rep i.inv t) (p t z) = _
  rw [b]
  exact Mor.aid_push _

end Earn
end Generic

variable [Serre.Available.{0}]
variable (a : Tube l H M)

abbrev Tube.collateral (r : Recipe a.U a.lamps Z) (cost : T → Qty) (p : T → Batch M.N) :
    Cuts Z (a.obj p) :=
  fun t z => a.via.sub (r.k (cost t) (p t) z)

theorem Tube.earn (ex : a.via.Exact) (r : Recipe a.U a.lamps Z)
    (cost : T → Qty) {p q : T → Batch M.N}
    {i : a.obj p ≅ a.obj q} (f : ∀ t, Tape M (p t) (q t))
    (e : a.send f = i.hom)
    (h : ∀ᶠ t in l, ∀ z, (mealMap a.U a.lamps (f t)).push (r.k (cost t) (p t) z) =
      r.k (cost t) (q t) z) :
    Earn (a.collateral r cost p) (a.collateral r cost q) i := by
  unfold send at e
  rw [earn_iff e]
  filter_upwards [h] with t h
  intro z
  exact (ex.sub_push ..).symm.trans (congrArg _ (h z))

