module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Assumptions
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.TensorIntertwining

/-!
# Computing pack on representatives, even if not good

We need only that the scrolls form an accurate pair.
For generators this says two points in the Hall given by
generator families have product given by the generator family
of tensor products.

Adapts Schanuel.Presentation.CellProduct, Schanuel.Presentation.TensorProduct, Schanuel.Presentation.CellGenerator.
Notably we have stricter size bounds on presentations;
passing through metric closure we can still get the exact formula
without size degradation.
The archimedean case would also follow from compatibility
with the old cell tensor and its exact formula on accurate
pairs of representatives. Here we prove both at once.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Hall

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.NumberTheory.Transcendence.Schanuel.Circuit
open OAI.Analysis

variable {ι : Type} [OperatorBounds] {C : PriceSystem ι} {X Y : Safe C.mood}
  (x : Hall C X) (y : Hall C Y)
  {p : Scroll C.mood X.bulk X} {q : Scroll C.mood Y.bulk Y}

lemma val_pack (hp : p.Good) (hq : q.Good)
    (ex : x.val = p.lat C) (ey : y.val = q.lat C) :
    (x ⊠ y).val = (p.pack q).lat C := by
  obtain ⟨r,_,t,e⟩ := pack_scroll x y hp hq ex ey
  have h : r = p.pack q := Scroll.ext t
  rwa [← h]

lemma val_pack_of_accurate (a : p.Accurate C q)
    (ex : x.val = p.lat C) (ey : y.val = q.lat C) :
    (x ⊠ y).val = (p.pack q).lat C := by
  let z : Room C (X ◇ Y).toReg := ⟨_, a.same_pack (ex ▸ x.same) (ey ▸ y.same)⟩
  have h (u : Hall C X) (v : Hall C Y) :
      gap z (u ⊠ v).point ≤ gap x u + gap y v := by
    induction u,v using Zone.induction₂ with
    | closed => exact isClosed_le (by fun_prop) (by fun_prop)
    | _ u v hu hv =>
      obtain ⟨p',hp,eu⟩ := hu
      obtain ⟨q',hq,ev⟩ := hv
      rw [← liftH_le (H := OAI.Analysis.RealGerm C.ultra), map_add, z.liftH_gap, x.liftH_gap, y.liftH_gap]
      change gap z.val (u ⊠ v).val ≤ _
      rw [val_pack u v hp hq eu.symm ev.symm, ex, ey, ← eu, ← ev]
      exact Scroll.gap_pack_le a p' q'
  symm
  apply eq_of_le_of_vol
  · have : z ≤ (x ⊠ y).point := gap_le_zero.mp (by simpa using h x y)
    exact this
  · rw [a.vol_pack, ← ex, ← ey, ← x.liftH_vol, ← y.liftH_vol, ← Zone.liftH_vol, ← map_add,
      LatticeAction.vol_pack]

lemma val_pack_of_briq {p : BoundedGenerator C.mood X.bulk X} {q : BoundedGenerator C.mood Y.bulk Y}
    (ex : x.val = p.scroll.lat C) (ey : y.val = q.scroll.lat C) :
    (x ⊠ y).val = (p.pack q).scroll.lat C :=
  (val_pack_of_accurate x y (Scroll.accurate_gen_left C p _) ex ey).trans (Scroll.pack_briq p q)

end OAI.NumberTheory.Transcendence.PeriodBounds.Hall
