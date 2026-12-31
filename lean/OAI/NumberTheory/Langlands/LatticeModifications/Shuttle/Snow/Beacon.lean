module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow.Glacier.Mast.Drop

/-!
# Winter Beacon criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow

open Supply Filter


open PIT Quilt
open scoped Ac

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
variable {A : Face} {q : ℤ} {r : Run A q} {n : ℕ}

open Probe _root_.CategoryTheory DG
variable {d : A → ℕ}




/-- A stampless dial. -/
structure Dial (H : Hedge M) (v : Viewer M) (d : A → ℕ) where
  w (s) : Staff H.st.U v d s
  foot : I → Tokens
  air s z : Air H.st ((w s).tile z) foot (A.extend z.level)
  patch : Patch H.st foot
  fresh x : H.Grown x → Apart H.st x.w foot

def Dial.float (p : Dial H v d) (g : Glacier H r) (h : Inside H.st p.foot g.G) (s) :
    g.Float v d s := ⟨p.w s,p.foot,p.air s,p.patch,h,p.fresh⟩

variable [Db.Law] [RoofLaw] [BUP.Law] [H.st.U.CI]
variable {D : DGCat.{0}}
variable (j : (cpx (Raw H v) ⇉ D).Obj)
variable (Ω : (D ⇉ Probe.cat ℚ d (weather H.st.U v).sea).Obj)
variable (J : (D ⇉ Probe.cat ℚ (Sum.elim d d) (weather H.st.U v).sea).Obj)

abbrev day (s) :=
  cpx.ι _ ⋙ j.h ⋙ Ω.h ⋙ facet d s (weather H.st.U v)
abbrev eve (s) :=
  cpx.ι _ ⋙ j.h ⋙ J.h ⋙ Shuttle.duet d s (weather H.st.U v)

/-- Sweep inventory required in addition to the price displays. -/
structure Beacon (μ : Stamp M) (p w : Dial H v d) : Prop where
  sep : Apart H.st p.foot w.foot
  one s : Nonempty (Single (p.w s) μ (day j Ω s))
  two s : Nonempty (Double (p.w s) (w.w _) μ (eve j J s))
  ret : Returns (w.w _) w.foot

variable [RangeLaw.{0}]
variable [Stable D] {P : Price D.triCat} {ζ : A → ℂ}
variable [PricingAPI] [SubLine.PatchAPI.{0}] [RegionAPI]
variable [StrictifyLaw] [SubLine.TipAPI.{0}]
variable [Console.RaceLaw] [Filler.Law] [GenerationAPI] [ZoomKit] [Console.BudgetLaw]
variable [Thermal] [BroadAPI.{0}]

lemma Beacon.showsClimate {μ} {p w} (b : Beacon j Ω J μ p w)
    (face : H.st.F.Nonempty) (sub : A ⊆ H.st.F) (slots : A.slots = H.st.F.slots)
    (f : μ.Final H.st) (even : Even H.st μ)
    (bright : Bright H.st v) (bank : PIT.Region M)
    (supply : ∀ᶠ i in H.st.U.f, (M.bench i).S.Bank (bank i))
    (dj : ∀ᶠ i in H.st.U.f, Disjoint (H.region i) (bank i))
    (h : Spring P ζ Ω J) (dc : P.DirectComplete)
    (long : ∀ s c z, Long (((eve j J s).obj c).obj z))
    (θ : (Col → ℚ) → ℝ)
    (cost : ∀ x, A.supports x → θ x = right d ζ (real (A.pack x))) :
    Climate j A P θ := by
  have t := p.patch.pair w.patch
  refine avalanche j Ω J h dc face sub slots
    (cup (Glacier.early H.st) (cup p.foot w.foot)) ?_
    ((Glacier.early_spare H.st).union t.2.batchSpare) ?_ θ cost
  · exact t.1.valid.mono fun _ k => Finset.union_subset (Glacier.early_valid ..) k
  · intro q r g fence
    have step : Inside H.st (cup p.foot w.foot) g.G := Inside.right.trans fence
    let m : g.Mast v d :=
      ⟨⟨μ,f,even⟩,Inside.left.trans fence,p.float g (Inside.left.trans step) _,
        w.float g (Inside.right.trans step) _,b.sep,bright,bank,supply,dj⟩
    exact m.blizzard j Ω J
      (m.heard (b.one _).some (b.two _).some (long _) b.ret)

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Snow
