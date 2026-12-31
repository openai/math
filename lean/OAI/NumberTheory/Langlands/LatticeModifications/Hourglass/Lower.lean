module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pass
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Neck
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Flicker
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Approach a marked test from larger widths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Filter Supply PIT FullTest
open scoped Ac Topology

variable {I : Type} {l : Hardware I} {s : Station I} {M : Machine I}


variable [Serre.Available.{0}] {S : Stock M} {z : Stamp M}

theorem stamped [FoilLaw] (b : Bare S.s l) (f : z.Final S.s) (torch : S.Torch)
    (y : Turn S.s l) (e)
    (fits : ∀ p, BroadL M S.s (mixed I) p → y.Opens p → S.Fit (marked z y.Y e * p)) :
    Passed S (marked z y.Y e) y.Opens := by
  refine ⟨fun {p} => fits p, ?_⟩
  intro n X pass h o
  let B := X.wl (marked z y.Y e)
  -- Need a pad D fresh even against uses of all vertices.
  have stock := torch.dock.aboard.stock
  obtain ⟨A,u,c⟩ := stock.inflating.usage_cover (fun v => (h v).usage)
  have fresh {D} (p : Permits y A D) (v) :
      ∀ᶠ i in S.U.f, Disjoint ((X.obj v).box.use i) (D i) := by
    filter_upwards [p.disjoint,c v] with i d e using d.mono_left e
  -- Choose pad vanishing, with vanishing annual test deficiency.
  obtain ⟨g,alarm⟩ := flicker S.U S.v B
  obtain ⟨D,p,w,t⟩ := withdraw y b.face stock u (fun i d => g i (.atom (deg d) (tUnit _)))
    (fun _ p r =>
      let read := read_raised b f torch.bright h o pass e p.usage p.apart (fresh p) r
      (alarm ((peg _ 0).sheet M) read.1).mp read.2)
  -- Inserting this diagonal prefix doesn't change the reading criterion.
  let term := peg D 0
  have n : ∀ᶠ i in S.U.f, 0 ≤ (term.text i).width := p.nonneg
  have k (v) : Shares S.s (B.obj v).box (term.sheet M * B.obj v).box :=
    pair b f (h v) (o v) _ p.usage
      (b.vanish p.usage.toAllowed p.nonneg w) p.apart (fresh p v)
  suffices S.ReadsBoard (B.wl (term.sheet M)) from
    ((S.reads_text B torch.dock term n k).mpr this).2
  have ok (v) : S.Fit (term.sheet M * B.obj v) :=
    (S.fit_text torch.dock _ term n (k v)).mp (fits _ (h v) (o v))
  exact ⟨ok, (alarm _ ok).mpr t⟩

theorem serve_of_fit [FoilLaw] (b : Bare S.s l) (f : z.Final S.s) (torch : S.Torch)
    (ph : PH S.s S.v z l)
    (fits : ∀ (y : Turn S.s l) e p, BroadL M S.s (mixed I) p → y.Opens p →
      S.Fit (marked z y.Y e * p)) :
    Served S z l := by
  have stamp := fun y e => stamped b f torch y e (fits y e)
  refine ⟨pays_exists S.s M b.rate, stamp, ?_⟩
  intro y e β h front pay
  constructor
  · intro p w o
    let X : Board M Idle 0 := ⟨fun _ => p, fun _ => .id _ _⟩
    exact (ph front.front pay e X (fun _ => o.applies (close w))).1 default
  · intro n X pass w o
    have legal := fun v => (o v).applies (close (w v))
    exact (ph front.front pay e X legal).2.2.mp
      ((stamp y e).exact pass w (fun v => (o v).toOpens))

/-- Passing on both sides of the speed crossing. -/
theorem serves [FoilLaw] (b : Bare S.s l) (f : z.Final S.s) (torch : S.Torch)
    (ph : PH S.s S.v z l)
    (fits : ∀ {x : Col → ℝ} {m : I → Marker} {a : Batch M.N},
    Aboard S.s S.v.lamp → Twinkle S.s x m a →
      ∃ c, ∀ᶠ i in S.U.f, (S.v.lamp i).ν (glow S.v.lamp a i) ≤ c) :
    Served S z l := by
  apply serve_of_fit b f torch ph
  intro y e p h o
  have ν (i) (X : (S.v.lamp i).C) : (S.v.lamp i).ν X = len _ X := by
    rw [Lamp.ν, torch.dock.factor, one_mul, Lamp.deep, torch.dock.depth]
    simp
    simpa using (len _).sb_add_quot (⊥ : Sb X)
  rw [Stock.Fit, S.U.ranked_ok]
  simpa only [ν] using fits torch.dock.aboard (shimmer b f h o e)

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
