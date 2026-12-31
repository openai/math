module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Bloom
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Staffed.Dove
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Orbit
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Fresh
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production

/-!
Propagation along active vacancy paths.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory Emission Supply PIT Cuisine Flight
open scoped Ac Topology

namespace Hold

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {X Y Z : Face}
variable [Serre.Available.{0}]

namespace Rider.Ready
variable {c : Rider x U m Y} (r : c.Ready) {w : Qty} {b : ℝ} {u v : c.V}
include r

omit [Serre.Available] in
private lemma glides (a : c.hedge.Grown u) (d : c.hedge.Grown v)
    {f : Shoot c.M u v} (g : f.tape.Glides U) {q} (pq : c.Pack q) :
    (c.step f q.box).Glides U := by
  let := pierKit
  have fin := r.age.final r.mast
  have fr {z} (h : c.hedge.Grown z) : Fresh U z.box c.t.batch := by
    rw [Fresh, Stamp.use]
    exact (fin.to_context (h.parcel ())).before.disjoint
  have out {z} (h : c.hedge.Grown z) : Fresh U (c.t.batch.mul z.box) q.box :=
    (fin.to_context (h.parcel ())).fresh (fin.to_use (h.parcel ()) pq r.age.scenery.roles_disjoint)
  have tm : Marked c.st c.t.mark (c.t.sheet Unit) := r.mast.normal.marked
  filter_upwards [fr a, fr d, out a, out d, tm.clean, pq.clean, g]
    with i f1 f2 o1 o2 c c' g
  exact PierKit.wr _ (PierKit.wl _ g c (Finset.disjoint_union_right.mpr ⟨f1.symm, f2.symm⟩))
    c' (Finset.disjoint_union_right.mpr ⟨o1.symm, o2.symm⟩)

variable [TowKit]

private lemma vacuum (a : c.Bloom w b u) (d : c.Bloom w b v)
    (f : c.hedge.Arrow u v) (g : f.shoot.tape.Glides U) : c.Vacuum f.shoot := by
  have width : u.width = v.width := add_right_cancel (a.width.trans d.width.symm)
  refine ⟨width, ⟨_, a.ranks, d.ranks⟩, ?_⟩
  intro q pq ok
  have ok' : Y.White (v.width + q.tag.width) := by rwa [← width]
  have right := d.wave_test r pq ok'
  rw [← width] at right
  exact r.age.iso_glide (a.wave_test r pq ok) right
    (f.legal.width.mono fun _ h => add_le_add_left h _)
    (glides r a.grown d.grown g pq)

theorem bridge (a : c.Bloom w b u) (d : c.Bloom w b v)
    (P : c.V → Prop) (step : ∀ {z z'}, c.Bloom w b z → c.Bloom w b z' →
       ∀ f : c.hedge.Arrow z z', c.Vacuum f.shoot → (P z ↔ P z')) : P u ↔ P v := by
  let N (z : c.V) := c.hedge.Grown z ∧ z.width = w - c.y.width ∧ PIT.rank _ U z.box = b
  have inN {z} (m : c.Bloom w b z) : N z :=
    ⟨m.grown, eq_sub_iff_add_eq.mpr m.width, m.ranks.eq⟩
  have sun := a.sunny
  have out {z} (h : N z) : c.Bloom w b z := by
    refine ⟨h.1, eq_sub_iff_add_eq.mp h.2.1, sun, ?_⟩
    rw [← h.2.2]
    exact (h.1.parcel ()).tends.congr fun _ => weight_word ..
  have go : Libration U c.hedge.region id N u v :=
    Hedge.librate (H := c.hedge) r.age.aboard.stock r.age.scenery.rolesSeed.has
      r.age.aboard.toFoundation.wealth r.age.scenery.regionSeed (inN a) (inN d)
  clear a d
  induction go with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | step a d f s =>
     let k : c.hedge.Arrow _ _ := ⟨f, s.legal rfl (.of_forall fun _ => le_rfl)⟩
     exact step (out a) (out d) k (vacuum r (out a) (out d) k s.glides)

end Rider.Ready
end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
