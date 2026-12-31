module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Watch
public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline
import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Charter

/-! # Lighting a common evaluation -/

@[expose] public section

noncomputable section


-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG Probe

variable {ι : Type} [Fintype ι]
variable {D : ι → ℕ}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ ι}
variable {G : Graph} {M : Metal}

namespace Licence

structure Fuel (d : ι → ℕ) (S : Test ι) : Prop where
  rich : ∃ b, S.Rich b
  axis : Axis d S
  cone : S.cone = Lab.orthant ι

namespace Watch

variable {C : DGCat.{0}} [Stable C]
  {S : Test ι} {R : Roll G S.Packet M.C.Obj} {p : (ι → ℂ) → Price C.triCat} {g : G.Rep C.Obj}
  (w : Watch D M R p g)

abbrev arrow {a b} (f : a ⟶ b) : w.seen a ⟶ w.seen b :=
  Functor.whiskerLeft (w.view.h ⋙ S.observe M.C) ((evaluation _ _).map f)

@[reassoc]
theorem arrow_iso (i) {a b} (f : a ⟶ b) (l r) :
    (w.arrow f).app (g.obj i) ≫ (w.iso i b r).hom =
      (w.iso i a l).hom ≫ R.map i f :=
  (w.frame.vertex _).naturality f l r

theorem isIso_arrow {a b} (f : a ⟶ b) [IsIso (S.gen.map f)] :
    IsIso (w.arrow f) := by
  have (X : C.Obj) : IsIso ((w.arrow f).app X) := by
    change IsIso ((w.view.h.obj X).h.map (S.gen.map f))
    infer_instance
  exact NatIso.isIso_of_isIso_app _

open CategoryTheory.Functor

/-- Readout of looking down the whole pencil. -/
def lightIso [CanvasLaw] (f : C ⟶ S.Rep M.C) (P : S.Pencil d s) :
    (f ≫ P.light M).h ⋙ (M.portrait d).view ≅
      (f.h ⋙ S.observe M.C) ⋙ (whiskeringLeft ..).obj P.f :=
  isoWhiskerRight (f.hComp _) _ ≪≫ isoWhiskerLeft _ (P.light_iso M)

variable [CanvasLaw] (P : S.Pencil d s)

abbrev flame : Light C M d := w.view ≫ P.light M

abbrev sightIso := lightIso w.view P

def traceIso (t : Line ℚ d) :
    Light.trace (w.flame P) t ≅ w.seen (P.f.obj t) :=
  isoWhiskerRight (w.sightIso P) ((evaluation ..).obj t)

def prints : Light.Frame (w.flame P) (R.via P.f) g :=
  (w.frame.via P.f).ofIso (g.postIso (w.sightIso P))

theorem prints_iso (i t h) :
    (w.prints P).iso i t h = (w.traceIso P t).app _ ≪≫ w.iso i _ h := rfl

theorem shines (y : M.Good) (v : Fuel D S) :
    Light.Shines (w.flame P) (Lab.orthant ι) s p 1 := by
  obtain ⟨_,r⟩ := v.rich
  let h := (r.priced y.complete).feasible
  obtain ⟨Q,c,hc⟩ := tariff (h := h) r v.axis v.cone y
  have u := P.shines M r (h := h) (L := Lab.orthant ι) (by rw [v.cone])
  rw [← one_mul (1:ℝ)]
  apply u.comp
  intro z hz
  rw [← hc hz]
  exact DMap.shows_one.mpr (w.display c hz)

end Watch
end Licence

namespace Studio.Valid

open Licence

variable [CanvasLaw] {U : Studio ι} {b}


/-- Domestic Watch from any sightline. -/
def watch (d : ι → ℕ) (v : U.Valid (Lab.orthant ι) b)
    {m} {Y : Mint U.heart} (y : Y.Good 1)
    (x : U.Sightline (Lab.orthant ι) m Y) :
    let A := U.stage (Lab.orthant ι)
    Watch d Y.metal (U.roll.post Y.up) (A.sec m).P.price (A.gen m) :=
  ⟨U.look Y (Lab.orthant ι) m,fun c z hz => by
    obtain ⟨_,q,hq⟩ :=
      tariff (h := (v.priced y).feasible) v.rich c.axis c.cone y.metal
    rw [c.eq q hz,hq hz]
    exact DMap.shows_one.mp ((v.look m y).shows hz),
    x⟩

end Studio.Valid

end OAI.NumberTheory.Langlands.LatticeModifications
