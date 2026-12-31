module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Drives
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.API
public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.API
import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Active
import OAI.ArithmeticGeometry.Langlands.Pack.Clean

/-! Sweepstakes: setting the clock. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open Analysis.Langlands ArithmeticGeometry.Langlands

open GaloisReciprocity Tiles Logic.Langlands.Pulse Sweep Real

variable [PeriodRings] {p : ℕ} [Fact p.Prime]
variable {X : Input p} {r : ℝ} {N : ℕ} [NeZero N]

structure Trial [Scope] [Clock] (T : ∀ [Tick], ℝ)
    (r K : ℝ) (n : ℕ) (d : ∀ [Tick], Drive X)
    (c : ∀ [Tick], Cartridge X d.m) : Prop extends Loaded r K n d c where
  tested : Pack.Tested uf (fun x => @T ⟨x⟩) (fun x => (@d ⟨x⟩).a)
  layers : Moderate base (glim (fun [Tick] => (d.a.layers : ℝ)))
  gap : PowerGap fuel (glim T).exp
  time : Moderate rate (glim T)

lemma Trial.ground [Scope] [Clock] {T : ∀ [Tick], ℝ}
    {K : ℝ} {n : ℕ} {d : ∀ [Tick], Drive X}
    {c : ∀ [Tick], Cartridge X d.m} (h : Trial T r K n d c) :
    Ground T X.s c.L where
  works := h.works
  bench b := ⟨h.bench _ b.good b.width, h.bench _ b.good b.width⟩
  threshold := by
    pulse [h.ok,grows (T := T) h.tested.big (2*K)] with v le
    linarith [v.threshold]
  good := by
    have big : Huge (glim T) := h.tested.big
    pulse [h.ok,good_band X big,grows big 0] with v good t
    intro q hq
    obtain ⟨lo,hi⟩ := Pack.mem_band.mp hq
    exact ⟨(v.good q).mpr (good q (Pack.mem_band.mpr ⟨by linarith,hi⟩)),
      fun _ => v.all.symm ▸ Subgroup.mem_top _⟩

/-- Loaded trial on a tested pad can stand against the proposed dimming. -/
def Stand (X : Input p) (r : ℝ) (N : ℕ) [NeZero N] : Prop :=
  ∀ [Scope] [Clock] {T : ∀ [Tick], ℝ}
    {K : ℝ} {n : ℕ} {d : ∀ [Tick], Drive X}
    {c : ∀ [Tick], Cartridge X d.m}, Trial T r K n d c →
    ∀ b : ∀ [Tick], Fin N → Band,
      ∃ e : ∀ [Tick], Deck c.L d.a,
        Enabled T (pfrac p) X.s e ∧ ¬ Dim T b e

variable [Sweep.API]

private lemma cannot [Scope] (armed : Armed) (stand : Stand X r N)
    (T : ∀ [Tick], ℝ) (d : ∀ [Tick], Drive X)
    (test : Pack.Tested uf (fun x => @T ⟨x⟩) (fun x => (@d ⟨x⟩).a))
    (sweep : Pack.Sweep False uf (fun x => @T ⟨x⟩) (pfrac p) X.s N (fun x => (@d ⟨x⟩).a))
    (size : Often (d.a.depth ≤ r*d.a.size))
    {z : HR} (small : Subpower (glim T).exp z)
    (mode : z = glim d.a.depth ∨ PowerGap (glim T).exp (glim d.a.g)) : False := by
  obtain ⟨clock,b,m,g,t,q⟩ := API.obstruction (T := T) (a := d.a) test sweep small
  obtain ⟨K,n,c,v⟩ := armed.rated X (m := d.m) (by intro; exact d.m_pos)
  have h : Trial T r K n d c := by
    refine ⟨⟨v,size,?_⟩,test,m,g,(t id).2⟩
    rcases mode with rfl|gap
    · exact .inl (t id).1
    · right
      rw [glim_inv, negligible_inv gap.ltO.ne_zero]
      exact (((between.trans credit).trans g).trans gap).not_moderate
  obtain ⟨e,f,a⟩ := stand h b
  exact a (q e f)

def WideTrial : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Input p) (r : ℝ), 1 ≤ r →
    ∃ (N : ℕ) (_ : NeZero N), 2 ≤ N ∧ Stand X r N

theorem tight_of_trial (armed : Armed) (holds : WideTrial) : Tight := by
  intro p _ X r hr
  obtain ⟨N,n,le,stand⟩ := holds p X r hr
  refine ⟨N,le,?_⟩
  intro I U T a deep size sweep
  obtain ⟨b,v,e⟩ := deep.toTested.clean
  have h := deep.of_eventuallyEq e
  let : Scope := ⟨I,U⟩
  refine cannot armed stand (T Tick.val) ⟨b Tick.val,v _⟩ h.toTested
    (sweep.of_eventuallyEq e) ?_ subpower_zero (.inr h.scale)
  change Filter.Eventually (fun i => (b i).depth ≤ r*(b i).size) U.f
  filter_upwards [size,e] with i j k
  rwa [← k]

theorem shallow_of_trial (armed : Armed) (holds : WideTrial) : Shallow := by
  intro p _ X r hr
  obtain ⟨N,n,le,stand⟩ := holds p X r hr
  refine ⟨N,le,?_⟩
  intro I U T a small sweep
  obtain ⟨b,v,e⟩ := small.toTested.clean
  have h := small.of_eventuallyEq e
  let : Scope := ⟨I,U⟩
  exact cannot armed stand (T Tick.val) ⟨b Tick.val,v _⟩ h.toTested
    (sweep.of_eventuallyEq e) (h.dims.mono fun _ g => g.2) h.depth (.inl rfl)

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
