module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Crane
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
Coil, and splitting every seed into wings.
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
open Cache.Freight

variable {c : Rider x U m Y}

namespace Rig
variable (r : Rig c)

lemma cold : c.Cold r.Z r.coil where
  ready := r.ready
  age := r.lot.total
  sub := r.lot.graft.symm.sub
  norm := by
    have y := r.ready.mast.normal.factor
    rw [r.ready.mast.mark] at y
    have both := y.mul r.lot.left.canon.normal.factor
    rw [mul_one] at both
    apply both.congr'
    filter_upwards [(r.lot.graft.symm.sync m U).unit] with i e
    dsimp [Station.unit, coil]
    rw [Bench.rank_tensor, e]
    ac_rfl

lemma seam : Seam U (dart ((Car.pair r r.brand.batch).mul c.y.box)
    (c.ice r.Z r.coil).box) := by
  apply Seam.dart
  have s := r.lot.graft.symm.sync m U
  have d := (r.lot.graft.symm.fork m U).apart r.ready.mast.normal.allowed r.lot.left.canon.normal.allowed
  filter_upwards [r.cold.shape, s.word, d] with i h e a
  rw [← r.ready.mast.mark] at e
  erw [← e, deg_union a] at h
  exact ⟨⟨(Equiv.prodPUnit _).trans (Equiv.prodPUnit _), fun _ => h.symm, fun _ => .refl _⟩⟩

end Rig

namespace Crane
variable {r : Rig c} {d : Crane r} {g : c.V} {w u : Qty} {a b : ℝ}

lemma hook_seam
    (aux : g.aux = d.bank)
    (deg_eq : ∀ᶠ i in U.f, deg (g.w i) = deg ((d.left g).w i) + deg ((d.right g).w i)) :
    Seam U (d.hook g) := by
  refine (Seam.band _).seq ((Seam.band _).seq (Seam.wl (Seam.dart ?_) _))
  filter_upwards [deg_eq] with i h
  refine ⟨⟨Equiv.prodPUnit _, fun _ => h.symm, fun _ => ?_⟩⟩
  change IsoA (d.bank i) (g.aux i)
  rw [aux]
  exact .refl _

lemma half_add (s : X.Graft Y Z) (x : X.supports w) (y : Y.supports u) :
    half X (w + u) = w := by
  funext i
  rw [half]
  split
  · next h => rw [Pi.add_apply, y _ (s.not_right h), add_zero]
  · next h => exact (x _ (fun e => h (Finset.mem_image_of_mem _ e))).symm

lemma static_wave {v : c.V} (white : r.X.White w) (e : v.width = w)
    (seed : Nest (m.station U r.X) x.scenery.rolesSeed v a) :
    Wave x U m r.X (r.brand.batch.mul v.box) w v.year a := by
  subst w
  have h := (r.lot.left.final r.lot.left.canon).one_swell (seed.parcel ()) white
  rw [← seed.rankEq]
  exact h

theorem Funded.full [Serre.Available.{0}] (f : d.Funded a b)
    (wx : r.X.White w) (sy : Sunny Y u)
    (h : d.drill.Cast g (w + u)) :
    d.Full g w u a b := by
  let y := u - c.y.width
  have wy : Y.supports y := sy.1.sub r.ready.tester.approaches.supports
  have e : g.width = w + y := by unfold y; rw [eq_sub_iff_add_eq.mpr h.width, add_sub_assoc]
  have l : half r.X g.width = w := e.symm ▸ half_add r.lot.graft wx.supports wy
  have t : half Y g.width = y := by
    rw [e, add_comm]
    exact half_add r.lot.graft.symm wy wx.supports
  have k := twin (r.lot.graft.fork m U) (l.symm ▸ wx.supports) (t.symm ▸ wy)
    h.grown.usage (by rw [l, t, ← e]; exact h.years) f.x f.y
  obtain ⟨left, right, deg_eq⟩ := k
  refine ⟨⟨static_wave wx l left, right.grown _ rfl rfl, eq_sub_iff_add_eq.mp t, sy, right.pace⟩,
     ?_, hook_seam h.aux deg_eq⟩
  filter_upwards [left.years, right.years, h.years] with i hl hr hg
  exact show (d.left g).year i + ((d.right g).year i + c.y.year i) = g.year i + c.y.year i from by
    rw [← add_assoc, show (d.left g).year i = w from hl.trans l, show (d.right g).year i = y from hr.trans t, hg, e]

end Crane
end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
