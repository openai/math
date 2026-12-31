module

public import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Piano
import OAI.NumberTheory.Langlands.PencilProbe
import OAI.NumberTheory.Langlands.Price.Compare

/-! # Lights and looks -/

@[expose] public section

noncomputable section

-- Control projection defeq costs on nested categories.
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Probe

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ ι}
variable [RoofLaw]

namespace Test.Pencil

variable {S : Test ι} (P : S.Pencil d s) (M : Metal)

/-- The canonical light on tester representations. -/
def light : Light (S.Rep M.C) M d :=
  DMap.mk (P.arm.pre M.C).enh

theorem lines_arm : lines P.arm = P.f ⋙ S.gen := P.lines_probe

def light_h : (P.light M).h ≅ (P.arm.pre M.C).h :=
  DMap.hMk _ ≪≫ eqToIso (Strict.enh_h _)

open CategoryTheory.Functor

def light_iso :
    (P.light M).h ⋙ (M.portrait d).view ≅
      S.observe M.C ⋙ (whiskeringLeft ..).obj P.f := by
  apply Iso.trans (isoWhiskerRight (P.light_h M) _)
  apply eqToIso
  have e : panel ℚ d M.C ⋙ (whiskeringLeft ..).obj (P.arm.pre M.C).h =
      (P.f ⋙ S.gen) ⋙ (underlying S.T M.C).flip := by
    rw [← lines_arm]
    exact (spec ℚ d).screen_pre _ _
  have k := congrArg Functor.flip e
  exact k

theorem draws {G : Graph} {R : Roll G S.Packet M.C.Obj} {x}
    (r : (S.portrait M).Draws R x) : Light.Draws (P.light M) (R.via P.f) x :=
  ⟨(r.some.via P.f).ofIso (x.postIso (P.light_iso M))⟩

theorem shines [PricingAPI] [PianoLaw]
    {b} (r : S.Rich b) {h}
    {L} (i : L.tube ⊆ S.cone.tube) :
    Light.Shines (P.light M) L s (S.venue M.price h).P.price 1 := by
  intro z hz w
  constructor
  intro _ m
  have a := P.display (h := h) r ⟨M.price,m.complete⟩ hz (i w)
  exact DMap.shows_one.mpr (a.of_iso (P.light_h M).symm)

end Test.Pencil

namespace Studio

variable (U : Studio ι) (L : Lab ι) (m : Seal.Mode)

/-- A light on the sealed category. -/
def lamp (Y : Mint U.heart) (P : U.test.Pencil d s) :
    Light ((U.stage L).sec m).C Y.metal d :=
  U.look Y L m ≫ P.light Y.metal


end Studio

end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG Probe

/-- Package of global seam assumptions needed for most station results.
All of them have to be proved. -/
class CanvasLaw : Prop where
  roof : RoofLaw
  sealLaw : SealLaw
  coin : CoinLaw
  mint : MintLaw
  prism : PrismLaw
  pricing : PricingAPI
  comparison : ComparisonAPI
  tariff : Test.TariffLaw
  piano : @Test.PianoLaw pricing

attribute [instance 10] CanvasLaw.roof CanvasLaw.sealLaw CanvasLaw.coin CanvasLaw.mint
  CanvasLaw.prism CanvasLaw.pricing CanvasLaw.comparison CanvasLaw.tariff

instance (priority := 10) [CanvasLaw] [PricingAPI] : Test.PianoLaw := CanvasLaw.piano

namespace Studio.Valid

variable {ι : Type} {U : Studio ι} {L : Lab ι} {b : ℕ}
  [CanvasLaw] (v : U.Valid L b)
  {Y : Mint U.heart} {r : ℝ}
  {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ ι}

include v

theorem priced (y : Y.Good r) : U.test.Priced Y.metal.price b :=
  v.rich.priced y.metal.complete

theorem shadow_beam (y : Y.Good r) (P : U.test.Pencil d s) :
    ProbeBeam L s ((U.film P).post Y.up)
      (U.test.venue Y.metal.price (v.priced y).feasible).P.price (U.shadow Y) 1 :=
  ⟨P.light _, P.shines _ v.rich v.inside, P.draws _ (v.toCorrect.shadow y)⟩


theorem works : U.Works L := by
  have y := U.heart.master.toGood
  have p := v.priced y
  let W := U.test.venue U.heart.mint.metal.price p.feasible
  let B : L.Venue :=
    { C := W.C
      P := ⟨W.P.price, W.P.χ⟩ }
  exact ⟨⟨B,U.shadow U.heart.mint⟩, fun _ hz => p.complete (v.inside hz),
    fun _ hz => p.bench.charge (v.inside hz), fun P => v.shadow_beam y P⟩

theorem ready : (U.stage L).Ready := v.works.ready

variable (m : Seal.Mode)

theorem look (y : Y.Good r) :
    (U.stage L).At m (U.test.venue Y.metal.price (v.priced y).feasible).P.price
      (U.shadow Y) r (U.look Y L m) := by
  obtain ⟨_,_,_,_,P,c,t⟩ := v.plank
  rw [Studio.look,dite_eq_left (v.priced y).feasible]
  exact v.works.transfer m P c t
    (fun _ h => m.complete ((v.priced y).complete (v.inside h)))
    (by simpa only [mul_one] using y)
    (v.shadow_beam y P)

variable (y : Y.Good r) (P : U.test.Pencil d s)
include y

theorem shines :
    Light.Shines (U.lamp L m Y P) L s ((U.stage L).sec m).P.price r := by
  simpa only [mul_one] using! (P.shines _ v.rich v.inside).comp (v.look m y).shows

theorem draws :
    Light.Draws (U.lamp L m Y P) ((U.film P).post Y.up) ((U.stage L).gen m) :=
  Light.draws_comp (P.draws _ (v.toCorrect.shadow y)) (v.look m y).gen

theorem beam : ProbeBeam L s ((U.film P).post Y.up)
    ((U.stage L).sec m).P.price ((U.stage L).gen m) r :=
  ⟨_,v.shines m y P,v.draws m y P⟩

end Studio.Valid
end OAI.NumberTheory.Langlands.LatticeModifications
