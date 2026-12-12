module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.OriginalSpaces

/-!
# Finite tests in original rooms

For realizing stable data to any accuracy (*Arithmetic estimates* H.9),
even if using data before recentering.
Directly exposing results from Current.Wash (modified adaptation;
the type abbreviations and realization predicate reexpress theirs),
and adding an explicit hole-cost test.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.InputTests
open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Reel SurfaceEnergy SurfaceMetric Filter _root_.Topology

variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy]

abbrev Prints (A : Reel F.sea.Reg) :=
  ∀ n j, Dome F.C F.Bin ((A.obj n).obj j).val

/-- Realization: Paint the approximants at every sufficiently high stage. -/
def Expose {A : Reel F.sea.Reg} (x : Prints F A) (p : F.room A) : Prop :=
  ∃ l, Tendsto l atTop (𝓝 p) ∧ ∀ᶠ n in atTop, F.Paint n (x n) (l n)

abbrev shows := (atTop : Filter ℕ).curry (F.u : Filter F.J)

structure Booth : Prop where
  has {A : Reel F.sea.Reg} (p : F.room A) : ∃ x, Expose F x p
  lit {A : Reel F.sea.Reg} (p : F.room A) (x : Prints F A)
    (h : ∀ᶠ n in atTop, F.Paint n (x n) p) : Expose F x p
  loc {A : Reel F.sea.Reg} {p q : F.room A} {x y} (h : Expose F x p) (k : Expose F y q) :
    Tendsto (fun i => dist (x i.1 i.2) (y i.1 i.2) / F.unit i.1)
      (shows F) (𝓝 (dist p q))
  pack {A B : Reel F.sea.Reg} {p : F.room A} {q : F.room B} {x y}
      (h : Expose F x p) (k : Expose F y q) :
    Expose F (fun n j => x n j ⊠ y n j) (p ⊠ q)
  gate {A B : Reel F.sea.Reg} {p : F.room A} {x} (h : Expose F x p) (g : A ⇝ B) :
    Expose F (fun n j => run (F.hatch (g.g n) j) (x n j)) (run g p)
  cost {A : Reel F.sea.Reg}
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {K : Type} [Finite K] {P : K → Port S} (hp : Legal P)
      {p : K → F.room A} {x : K → Prints F A} (h : ∀ k, Expose F (x k) (p k)) :
    Tendsto (fun i => fee P (fun k => x k i.1 i.2) / F.unit i.1 ^ 2)
      (shows F) (𝓝 (fee P p))
  high : (shows F).map Prod.fst = atTop

def Again : Prop :=
  ∀ [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy], Booth F

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.InputTests
