module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Playbill
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Drum.Chord
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Factory
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.ShelfAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Margin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Turn
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.SewRuns
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.ForkClear
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Sunshine

/-! Rotor factory performance on a spindle. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Arith GaloisReciprocity
open Winding Mixed

variable {B : Base} [Ambient B.R] [B.Regular] [B.R.Full] [B.R.Excess] [ShelfAPI]
    {s : Spindle B.R} {K : GField} (hs : s.Valid B.pal Set.univ 1)

include hs

private theorem drumTray (p : Nat.Primes)
    (d : Drum B.R K) (wire : d.toEpochWire = stage s K d.w) :
    d.Tray p (B.prime p).canSpec := by
  cases d with
  | mk t w pos i slots =>
    change t = stage s K w at wire
    subst t
    exact ⟨_, spindle_shelf hs p pos, rfl⟩

variable [LMS.CompletionTheory.{0}] [FormComplete B.R]
    [KernelDiffAPI] [HaveCanSpec]
    {p : Bool → Nat.Primes} (hp : Distinct (ends B p))
    {l : ∀ i, Halo (ends B p i)}
    (stitch : ∀ i, (l i).Stitches)
    (cred : Drum.Credible (ends B p false).canSpec (l false))
    {S : Static} {M : Mount S B.R} {C : Climate S} (h : M.Valid) (hc : Breeze C)
    {ℓ : ℕ} [Fact ℓ.Prime] (sym : (p false).val = ℓ)

include hp stitch cred hc sym

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : ZpMatRep ℓ (AbsGal ℚ) ι}
    {n : ℕ} {I : Type} [Finite I] {r : Recipe K.G I} {τ β m a b z : ℝ}

private theorem run
    (played : Played (B := B) (stage s K))
    (stable : ∀ d : Drum B.R K, d.Stable h)
    (cost : WindCost B (pattern h C) ρ ⊥ a)
    (margin : Margin ⊥ K (p false) m)
    (ge : quota (p false) (sunrise m) b a ≤ z)
    (enc : Encoding ρ n K r) (fr : r.Frame C β) (hb : 1 ≤ β) (ht : 0 < τ)
    (song : Duet s h C ρ l b n r τ) :
    ∃ t, Runs (shows s K) (lobby B p) M (r.palette C) t z β τ := by
  obtain ⟨pin, duo, pay⟩ := song
  refine ⟨sew pin, hp.sew_runs r h hc.toValid (fun _ h => h) pin
    duo.neutral duo.clear duo.latch ?_⟩
  refine turn sunshine sym h hc cost played enc fr hb ht
    ?_ duo.neutral (clear_pin r h duo.neutral C)
    (Fork.clear_thermal h duo.neutral hc.toValid _ duo.clear) ge
  intro d wire
  have tray := drumTray hs (p false) d wire
  obtain ⟨c, calm⟩ := tray.calm h margin margin.nonneg
  refine ⟨stable d, _, c, _, calm,
    tray.consistent h cred (pin false).hot, duo.quiet d,
    d.adjust h C hc.toValid hp stitch ht.le r pin (duo.cold d), ?_⟩
  intro i
  rw [show (B.prime (p false)).canSpec.lossAt (B.prime (p false)).len (ι := K.G) =
    (ends B p false).canSpec.loss from funext fun X => funext fun x => Specialization.lossAt_len ..]
  exact pay d wire i
end

variable [PeriodRings] [RedBounds] [PNT.PDiffLaws]

/-- Uniform rotor factory given the concert and raw padding stability. -/
theorem performance
    (good : ∀ {w}, 0 < w → ∀ K, GoodWire B K (stage s K w) w)
    (stable : ∀ K (d : Drum B.R K), d.Stable h)
    {X : Interp.Input ℓ} (showing : Concert s h C X.ρ l) :
    Factory (shows s) (lobby B p) M C X := by
  obtain ⟨a, b, cost, song⟩ := showing
  obtain ⟨m, margin⟩ :=
    margin_levels X.ρ X.geom.isContinuous X.geom.finitelyRamified ⊥
  have played (F : GField) : Played (B := B) (stage s F) :=
    ⟨fun hw => (spindle_shelf hs (p false) hw).slots F, fun hw => good hw F⟩
  refine ⟨quota (p false) (sunrise m) b a, ?_⟩
  intro z ge n I _ _ r enc β τ hb ht fr
  exact run hs hp stitch cred h hc sym (played _) (stable _) cost
    (by simpa only [show p false = ⟨ℓ, Fact.out⟩ from Subtype.ext sym, bot_sup_eq] using
      margin n enc.n_pos) ge enc fr hb ht
    (song _ n I r enc.toLive fr.theta_pos τ ht)

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
