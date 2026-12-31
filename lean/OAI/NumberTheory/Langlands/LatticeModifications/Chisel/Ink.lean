module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel.Paint
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Forecast
public import OAI.NumberTheory.Langlands.LatticeModifications.Slope.Lift
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MatchAPI
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.AxisArc
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Plain
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Site

/-!
# Exact star comparison from the forecast
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chisel

open AlgebraicGeometry.Langlands
open FieldSetup FieldSetup.Scope.Quake Filter _root_.Topology Gale Berk
set_option autoImplicit false

universe u

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type u} {U : UFrame I}
  {r : Station I l y} {A : Badges}

variable {k : ℕ} {v : Venue l y} (w : Paint S A.slots k)

-- Fixed canopy/slot data; along lifted curves here there is no
-- voltage expenditure and no pole error budget.
private def tent : Camp v A.slots where
  D := (v.quake k).Pair
  pose := w.pose
  canopy _ _ := Canopy.plain _

private lemma nice (N) : (tent w (v:=v)).Good 0 N :=
  Camp.Good.mono (fun _ _ => Canopy.good_plain _) le_rfl (Nat.zero_le N)

set_option backward.isDefEq.respectTransparency.types false in
private lemma cheap (x) (a : Arrays S A.slots) :
    cost a ((tent w (v:=v)).volt x) = 0 := by
  have h := nice w (v:=v) 0
  simp [cost, Camp.volt, fun j s => (h j s).volt_zero]

variable [Wall.MatchAPI]
  (hn : ∀ s, Neutral l.perm ((y k).profile s).word)

private lemma accent (B : Sheet p) (path : B.Pt → (v.quake k).Pair)
    (ha : ∀ s, ∃ a : ((v.quake k).scene s (hn s)).FlatArc B.A,
      ∀ t, a.strings t () = (path t).string s) (N) :
    (tent w (v:=v)).Accent B 0 0 N path 0 := by
  refine Camp.Accent.mono ?_ le_rfl le_rfl (Nat.zero_le N)
  constructor
  · intro z z'
    exact (w.pose_label _).trans (w.pose_label _).symm
  · intros; rfl
  · intro j s; rw [w.eq_here j]
    let V : Viewlet l y Unit := ⟨fun _ => k, fun _ => s,fun _ => hn s⟩
    have h : V.Sees v ((v.quake k).scene s (hn s)) := .refl
    obtain ⟨a,ha⟩ := ha s
    have hac := Canopy.Good.accent_path (i:=()) h (nice w 0 w.here s) path
      a.path a.harbor (fun t => ha t)
    simp only [Wall.Scene.Path.voltage_zero _ a.harbor] at hac
    exact hac


variable {N : ℕ} {α σ H : ℝ}
  {rain : v.Pose A.slots → ℝ} {a : Arrays S A.slots}
  (g : Forecast v A.slots rain (v.Court A N) a (σ * H) 0 α N)

open scoped Classical in
private def ink (x : (v.quake k).Pair) : ℝ :=
  if Cool x N then g.u (tent w) x / σ + α * H else 0

include hn

private lemma wet (hw : w.Level N) (hs : 0 < σ)
    (B : Sheet p) (hc : IsCurve B.A) (hcov : ∀ t ∈ inner (K p) B.A, Covered (K p) t)
    (path : B.Pt → (v.quake k).Pair)
    (ha : ∀ s, ∃ a : ((v.quake k).scene s (hn s)).FlatArc B.A,
      ∀ t, a.strings t () = (path t).string s)
    (x : (v.quake k).Pair) (hp : ∀ t, Cool (path t) N ↔ Cool x N) :
    WPSHOn (inner (K p) B.A) (fun t => -ink w g (path t)) := by
  by_cases h : Cool x N
  · obtain ⟨b,hb,he⟩ := g.arc (nice w N) B (Set.left_mem_Icc.mpr le_rfl)
      (accent w hn B path ha N) (fun z => w.court hw ((hp z).mpr h))
    have hm (t) : g.u (tent w) (path t) = b t := by
      simpa [cost, sub_eq_zero] using he t
    convert ((hb hc).const_mul (inv_nonneg.mpr hs.le)).add
      ((harmOn_const _ (-(α*H))).wpshOn hcov) using 1
    ext t
    rw [ink,ite_eq_left ((hp t).mpr h),hm,Pi.neg_apply]
    ring
  · simp [ink,hp,h]
    exact (harmOn_const _ _).wpshOn hcov

private lemma ink_lift (hw : w.Level N) (hs : 0 < σ)
    {r : S.Reading} {c} (hq : Sound (v.quake k) c)
    (W : (lot (v.quake k) r c).Window (Grain p))
    (hW : FieldSetup.Scope.Quake.Chart W 0) (hlo : W.lo ∈ (lot (v.quake k) r c).D) :
    W.Lift (ink w g) := by
  intro x hx B hc hcov o δ ho hd
  have : Nontrivial B := ⟨0,1,fun h => (zero_ne_one (α:=Grain p)) (by simpa using congrArg o h)⟩
  obtain ⟨path,_,hstep,hbase,_,_,h⟩ := hW.arc le_rfl hx
    (fun i => Ban.of (Grain p) B (δ i))
    (fun i => (Ban.norm_le_iff zero_le_one).mpr fun t => by simpa using hd t i)
  refine ⟨path,hbase o (by simpa using ho),by simpa using hstep,?_⟩
  refine wet w hn g hw hs (Sheet.of B) hc hcov path (fun s => ?_) W.x.center ?_
  · obtain ⟨_,a,_,_,ha⟩ := h s (hn s)
    exact ⟨a,ha⟩
  · intro t
    exact hq.cool hlo (hstep t).1 _

lemma existence (lift : Slope.LiftLaw) (hw : w.Level N) (hs : 0 < σ)
    (hr : ∀ x, 0 ≤ rain x) (r : S.Reading) {c} (hq : Sound (v.quake k) c)
    (g : Forecast v A.slots rain (v.Court A N) a (σ * H) 0 α N) :
    ∃ f : (v.quake k).Pair → ℝ, Priced r c f ∧
      ∀ x, Cool x N → f x ∈ Set.Icc (rain (w.pose x)/σ) (rain (w.pose x)/σ + 2*α*H) := by
  have hm (x) (h : Cool x N) :
      ink w g x ∈ Set.Icc (rain (w.pose x)/σ) (rain (w.pose x)/σ + 2*α*H) := by
    have he := g.estimate (nice w N) (d:=x) (w.court hw h)
    erw [cheap, add_zero, abs_le] at he
    change -_ ≤ _ - rain (w.pose x) ∧ _ - rain (w.pose x) ≤ _ at he
    rw [ink,ite_eq_left h,Set.mem_Icc]
    constructor <;> field_simp <;> linarith [he.1,he.2]
  refine ⟨ink w g,⟨?_,fun W hW hlo => lift (ink_lift w hn g hw hs hq W hW hlo)⟩,hm⟩
  intro x
  by_cases h : Cool x N
  · exact (div_nonneg (hr _) hs.le).trans (hm x h).1
  · rw [ink,ite_eq_right h]

end OAI.NumberTheory.Langlands.LatticeModifications.Chisel
