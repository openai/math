module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourSlide
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourInk
import OAI.NumberTheory.Langlands.Fr.FramedBasic
import OAI.NumberTheory.Langlands.BLine.HarmBasic

/-!
# Ride drift

A uniformly ringing family of valid rides has the required analytic
variation and is uniformly within grids. Along a study where period
is fixed, cost is constant by the price cancellation. This completes
the motion needed to apply the potential comparisons.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Fr Digit Real Filter

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Ride

open AlgebraicGeometry.Langlands

open Pass Grid
open scoped Berk

structure Ringing (X : Sheet p) (r : X.Pt → Ride p ι) : Prop where
  step : StepOn (fun u z => (r z).run u) (slit p)
  pass : ∀ u ∈ slit p, Pass.Ringing X fun z => (r z).run u

/-- Abbreviate duration constraints computed using calibration. -/
def Duration (W : World) (a : Slice) := Set.Icc (W.botDur a) (W.topDur a)

variable {X : Sheet p} {r : X.Pt → Ride p ι} {W : World} {a : Slice}
  {g : Gear} {Z : X.Pt → Traj p ι} {T : ℝ}

omit [DecidableEq ι] in
private lemma depth (hc : Cal p ι W a g) (ht : T ∈ Duration W a) {u} (hu : u ∈ slit p) :
    T * exp (-u) ∈ Set.Icc (g.h + g.h) (W.topDur a * p.val) := by
  have nn := hc.room.bot_nonneg.trans ht.1
  exact ⟨(hc.room.small.trans ht.1).trans
    (le_mul_of_one_le_right nn (exp_neg_bounds _ hu).1),
    mul_le_mul ht.2 (exp_neg_bounds _ hu).2.le (by positivity) (nn.trans ht.2)⟩

private lemma uniform_step {α β : Type} {f : ℝ → α} {s : Set ℝ}
    (h : StepOn f s) {l : Filter β} (P : α → β → Prop)
    (g : ∀ u ∈ s, ∀ᶠ y in l, P (f u) y) : ∀ᶠ y in l, ∀ u ∈ s, P (f u) y := by
  have H : ∀ᶠ y in l, ∀ x ∈ f '' s, P x y :=
    (eventually_all_finite h.finite_image).mpr (by rintro _ ⟨u, hu, rfl⟩; exact g u hu)
  exact H.mono fun _ h u hu => h _ ⟨u, hu, rfl⟩

namespace Ringing

variable (h : Ringing X r) (hc : Cal p ι W a g) (hv : ∀ z, (r z).Valid (Z z) g)
include h hc

lemma edge : ∀ᶠ n in atTop, ∀ z, Edge n (W.topDur a) (lo (r z).clasps) (hi (r z).clasps) := by
  let D := W.topDur a * p.val
  filter_upwards [uniform_step h.step (fun x n => ∀ z,
      SubAt D (rat (Grid.bot p ι n)) (x z).last ∧ SubAt D (x z).first (rat (Grid.top p ι n)))
    (fun u hu => (((h.pass u hu).last.edge D).and ((h.pass u hu).first.edge D)).mono
      fun n e z => ⟨(e.1 z).2, (e.2 z).1⟩)]
    with n hn z
  have ht : W.topDur a ∈ Duration W a := ⟨hc.long.le, le_rfl⟩
  exact ⟨fun u hu => (hn u hu z).1.mono (depth hc ht hu).2,
    fun u hu => (hn u hu z).2.mono (depth hc ht hu).2⟩

include hv

lemma setUp (hz : ∀ z, (Z z).Sane) (hb : ∀ z, (Z z).Bounded W.K) :
    ∀ᶠ n in atTop, ∀ z, SetUp W a g (Z z) (r z) n := by
  have ht := hc.room.bot_nonneg.trans_lt hc.long
  exact (margins Z _ (fun z => (hv z).spine) hb ht hc.thickness (h.edge hc)).mono
    fun n e z => ⟨hc, hz z, hb z, hv z, e z⟩

open _root_.Topology

lemma stable (z : X.Pt) :
    ∀ᶠ z' in 𝓝 z, ∀ n, Grid.Same ((r z').seat W a n) ((r z).seat W a n) := by
  filter_upwards [uniform_step h.step
    (fun x z' => ∀ D ∈ Set.Icc (g.h + g.h) (W.topDur a * p.val),
      (x z').mix D live = (x z).mix D live)
    (fun u hu => (h.pass u hu).stable (fun z => (hv z).pass u hu) hc.room.nonneg z _)]
    with z' hz n
  have he T (ht : T ∈ Duration W a) :
      Set.EqOn ((r z').shell n live T) ((r z).shell n live T) (slit p) :=
    fun _ _ => congrFun (shell_eq n (fun u hu => hz u hu _ (depth hc ht hu))) _
  exact ⟨he _ ⟨hc.long.le, le_rfl⟩, he _ ⟨le_rfl, hc.long.le⟩⟩

variable {S : Study (K p)} {V : Set (BLine (K p))} {f : K p → X.Pt}

lemma presents [ShapeAPI p.val] [ShellAPI]
    (reg : ∀ b : Ban (K p) X.A, S.RegOn V (fun t => Ban.eval (f t) b))
    (ht : T ∈ Duration W a) :
    ∀ᶠ n in atTop, PresentedOn S V (fun t => (r (f t)).shell n live T) := by
  choose! s sL eq using fun (x : X.Pt → Pass p ι) (g' : Pass.Ringing X x)
    (hv' : ∀ z, (x z).Valid g.k g.h g.l) => g'.poster hv' hc.room.nonneg
  have hi u (hu : u ∈ slit p) := fun z => (hv z).pass u hu
  filter_upwards [Bulb.presents _ (h.step.map s)
    (fun u hu => sL _ (h.pass u hu) (hi u hu)) (hc.room.bot_nonneg.trans ht.1)
    (hc.room.small.trans ht.1) reg] with n hn
  refine hn _ (fun t u hu => ?_)
  rw [shell_apply _ _ _ _ hu]
  exact congrArg _ (eq _ (h.pass u hu) (hi u hu) (f t) _ (depth hc ht hu).1)

end Ringing

def sound (r : Ride p ι) :=
  listen p (fun u => (r.run u).sound true live + (r.run u).sound false live)

variable [ClaspAPI p.val]

local notation "rel" n:arg => Period.Rel (Grid.top p ι n) (Grid.bot p ι n)

lemma SetUp.cost {n} {z : Traj p ι} {r : Ride p ι} (h : SetUp W a g z r n)
    (ht : T ∈ Duration W a) :
    (physical p (rel n)).cost (r.shell n live T) =
      -(z.Λ.atP (Grid.top p ι n)).logVol * T + r.sound := by
  rw [shell, h.exactness.cost (h.valid.live.spaced h.valid) ht.1 ht.2,
    show (fun u => (r.clasps u).mid) = z.M from h.valid.spine.mid,
    rate_eq h.sane, add_assoc, clasp_moment, clasp_rest]
  congr 1
  exact (listen.add (h.valid.step.map fun x => x.sound true live)
    (h.valid.step.map fun x => x.sound false live)).symm

namespace Ringing

variable [ShapeAPI p.val] [ShellAPI]
  (h : Ringing X r) (hc : Cal p ι W a g) (hv : ∀ z, (r z).Valid (Z z) g)
  (hz : ∀ z, (Z z).Sane) (hb : ∀ z, (Z z).Bounded W.K)
include h hc hv hz hb

open BLine

lemma moves {S : Study (K p)} {V : Set (BLine (K p))} (ho : IsOpen V)
    {f : K p → X.Pt}
    (reg : ∀ b : Ban (K p) X.A, S.RegOn V (fun t => Ban.eval (f t) b))
    {Λ} (hΛ : ∀ t, pt t ∈ V → (Z (f t)).Λ = Λ) (ht : T ∈ Duration W a) :
    ∀ᶠ n in atTop, MovesOn S V (fun t => (r (f t)).shell n live T) := by
  filter_upwards [h.setUp hc hv hz hb, h.presents hc hv reg ht] with n hn hp
  let c := -(Λ.atP (Grid.top p ι n)).logVol * T + (r (f 0)).sound
  refine ⟨hp, (harmOn_const c).congr fun x hx => ?_⟩
  filter_upwards [tendsto_pt_cn x (ho.mem_nhds hx)] with t ht'
  rw [(hn _).cost ht, hΛ _ ht']
  have : (r (f 0)).sound = (r (f t)).sound :=
    listen.congr fun u hu => (h.pass u hu).sound _ _
  rw [← this]

lemma drift (per : ∀ x : Berk X.A, ∃ Λ, ∀ᶠ z in x.cn (K p), (Z z).Λ = Λ) :
    Grid.Drift X Z (fun n z => (r z).seat W a n) where
  period := per
  uniform z := ⟨_, h.stable hc hv z, Eventually.of_forall fun n _ he => he n⟩
  arc _ _ ho _ _ reg _ hΛ :=
    (h.moves hc hv hz hb ho reg hΛ ⟨hc.long.le, le_rfl⟩).and
      (h.moves hc hv hz hb ho reg hΛ ⟨le_rfl, hc.long.le⟩)

end Ringing

end Ride

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
