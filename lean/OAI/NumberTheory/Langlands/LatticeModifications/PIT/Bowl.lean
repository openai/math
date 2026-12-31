module
public import OAI.NumberTheory.Langlands.Chinaware
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.PorcelainSight

/-!
# Retail

Secure the reader of an actual Venue. We take both versions: the
paid reader, and the viewer reader when it's eligible for such use (the
window should be full and the clock cleared).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open ArithmeticShtukas
open Filter
open scoped Ac

variable {I D ι : Type} [Serre.Available.{0}]

lemma LightPath.inlay_fare {p : I → Film} {H} (L : LightPath p H) (U : UFrame I) :
    Porch.Fare (L.inlay U) :=
  ⟨L.inlay_exact _, L.elen_inlay _⟩

namespace Office
variable {M : Machine I} {o : Office M D} {e : Edict M D ι}

def Lacquer.retail (v : o.Lacquer e) :
    o.Retail e (o.reader e.st.U) where
  cabinet := o.backing e.st
  fare := (amberPath o.ink).inlay_fare _
  priceTag _ hx := (v.stout hx).sight
  rim hx b := (v.stout hx).sight_rim b (v.stout hx).auth
  square hx hy f h := (v.stout hx).sight_square (v.stout hy) f h

lemma FullWindow.sub {s : Station I} {x : Sheet M.N D}
    (h : o.FullWindow s x) (g : o.ClearGlass) :
    ridge.sub s.U o.ink (o.room x false) = ⊤ ∧ ridge.sub s.U o.ink (o.room x true) = ⊥ := by
  have ft : ∀ f : ∀ i, Sb (o.obj x.box i), Footed s.U o.ink f := by
    intro f
    refine ⟨1,.of_forall fun i => ?_⟩
    have z : (o.ink i).depth _ = 0 := g.clear i (o.obj x.box i)
    have kill : (o.ink i).force (o.obj x.box i) 1 = 0 := by
      rw [Film.force, z, Mor.zero_seq]
    change ((o.ink i).force (o.obj x.box i) 1).range ≤ _
    rw [kill, Mor.range_zero]
    exact bot_le
  constructor
  · refine Eq.trans ?_ ((ridge s.U o.ink).plan.sub_top (o.land s x))
    exact ridge.lift_eq (ft _) (ft _) (h.hi.trans (Fuse.cut_top _ _).symm)
  · refine Eq.trans ?_ ((ridge s.U o.ink).plan.sub_bot (o.land s x))
    exact ridge.lift_eq (ft _) (ft _) (h.lo.trans (Fuse.cut_bot _ _).symm)

def Lacquer.retailGlass (v : o.Lacquer e)
    (g : o.ClearGlass)
    (full : ∀ {x}, Valuable e.st e.head x → o.FullWindow e.st x) :
    o.Retail e (o.toViewer.reader e.st.U) := by
  have b : ∀ {x}, Valuable e.st e.head x → o.Bounded e.st x.box :=
    fun hx => (v.stout hx).bounded_glass (full hx)
  exact {
    cabinet := g.backing e.st
    fare := g.path.inlay_fare _
    priceTag x hx := g.sight e.st x (b hx)
    rim hx k := by
      cases k
      · exact (g.sight_hi ..).trans ((full hx).sub g).1.symm
      · exact (g.sight_lo ..).trans ((full hx).sub g).2.symm
    square hx hy f _ := g.sight_square e.st (b hx) (b hy) f
  }

end Office

namespace Office

variable {M : Machine I} {o : Office M D} {s : Station I} {e : Edict M D ι}

omit [Serre.Available] in
lemma Roasty.roast (h : o.Roasty s) (d : D) (b : Bool) (x : Qty) :
    (o.duo.cut d b).Roast s x :=
  let ⟨n,r⟩ := h d
  ⟨n,fun _ _ m _ _ z => r b m z⟩

lemma make_lacquer [AddCommGroup D] (h : o.Roasty e.st)
    (adj : e.st.Adjusted)
    (lit : ∀ x : Sheet M.N D, Lit e.st e.head x → Valuable e.st e.head x)
    (law : o.Laws e) :
    o.Lacquer e where
  roasty := h
  valuable := lit _
  stout v := (law.rules v).stout adj v.swarm
    (.of_forall fun i => (law.full i).toGood)
    (fun _ => h.roast ..)

open Supply
open scoped _root_.Topology

omit [Serre.Available] in
/-- Version of `Plate.roast_of_cover` with depth uniformity in the
plate pair and no need for the reserve. -/
lemma make_roasty
    (raw : ∀ d, ∃ n, ∀ b i A, (o.ink i).foot _ n ≤ (o.duo.cut d b).cut i A)
    (deficiency : ∀ {x A μ}, Mark s x A μ → ∀ {r}, Auth s A r →
        Tendsto (fun i =>
          (o.ink i).value ((o.lamp i).eye.map ((r i).map (A i))).range.quot / s.unit μ i)
          s.U.f (𝓝 0)) :
    o.Roasty s := by
  intro d
  obtain ⟨n,u⟩ := raw d
  refine ⟨n,?_⟩
  intro b x A μ m r ok
  apply squeeze_zero' _ _ (deficiency m ok)
  · exact .of_forall fun _ =>
      div_nonneg (Film.value_nonneg ..) (Scale.unit_pos ..).le
  · exact .of_forall fun i =>
      div_le_div_of_nonneg_right (Film.crack_push (u b i _) _) (Scale.unit_pos ..).le

end Office
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
