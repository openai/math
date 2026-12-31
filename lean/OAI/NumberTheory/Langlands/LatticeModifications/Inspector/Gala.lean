module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Garnish
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Pouring.Foundry
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Manna
import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.ClinicPlus
import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Coverage

/-!
# Paid ribbons authenticate point maturity on ordinary years.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open Filter Supply KH Filigree
open scoped _root_.Topology Ac
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [Serre.Available.{0}] [VelocityKit.{0}] {B : Backdrop} {o : Outpost B}
  {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I} {g : Rise l Unit}

variable {d : Deck U} {t : Terrain l y} {F' f : Face} {j : ℕ}
    {a : District g} {q : ℚ} {r : Ribbon o S}

variable {D : Daylight S} {H : Legend.Patch l} {K : Set S.clock.Color}
    (cam : Campaign a D H d (fun _ => t) F' f j K)
    (paid : a.Paid d (fun _ => t) f j K (fun _ => r))
    (balm : Balm o l D)
    (ab : Abundant o D H)
    (pour : Pouring o D H)

section

private lemma pass {u : Dose o l} {φ : u.Fleck j} {b}
    (h : Employed u φ b) {w : u.I → Sigils}
    (e : ∀ᶠ i in u.U.f, w i = u.word i)
    (k : u.I → ∀ w, o.Cuts S w) :
    Query.Pass u.U.f
      (fun i => Terrain.wax o (u.T i) φ.blot (φ.center i) b (w i))
      (fun i => k i (w i)) ↔
    (u.lease φ).Redeems u.U b (fun i => k i _) := by
  have := h.ci
  obtain ⟨_,pos,settles⟩ := h.settles
  refine Iff.trans ?_ (Terrain.pass_wax (settles.redeemable pos) _)
  constructor
  · intro hy n
    filter_upwards [e,hy n] with i he hi
    rw [he] at hi
    exact hi
  · intro hy n
    filter_upwards [e,hy n] with i he hi
    rw [he]
    exact hi

include balm in
private lemma activated {u : Dose o l} {φ : u.Fleck j} {b}
    (hc : u.Healthy f) (live : XP.Live f q u.A.width b) (bp : 0 < b)
    (ci : u.U.CI) (morning : Morning D u.U u.T f φ q) :
    Employed u φ b := by
  obtain ⟨awake,c,hc',settles⟩ :=
    balm hc.fits hc.climate hc.on hc.mild live bp morning
  obtain ⟨-,slots,ord,nw,x,_,_,light,-⟩ := morning
  have sl := slots_badges hc.on live bp slots
  exact ⟨ci,hc.climate.valid hc.on,awake,sl,ord,nw,⟨x,light⟩,
    caged _ _ _ (light.cased nw) sl, c,⟨Rat.cast_pos.mpr bp,hc'⟩,settles⟩

variable {s : Sprig g} {w : I → Sigils} {b : ℚ}

include cam

omit [VelocityKit] [Serre.Available] in
private lemma morning (well : Well a s) :
    Morning D U _ f (s.fleck (fun _ => t) j) (a.rate K) :=
  cam.host.dayMorning cam.sound well.1 (cam.sound.pos _) (by linarith [cam.sound.pos K])

include balm

private lemma wages (well : Well a s) (bp : 0 < b) :
    ∀ᶠ i in U.f, ∀ A z, Ticket (d.epoch.inn i) f (a.rate K) b w A z →
      Employed (stayDose d t i A z) (s.fleck _ j) b := by
  have fits : Terrain.Fits f t :=
    (cam.fitting.mono cam.sub).fits.exists.choose_spec
  filter_upwards [morning_snapshots (morning cam well)] with i mor
  intro A z h
  refine activated balm ⟨fits,?_,h.on,h.mild⟩ h.live bp (h.ci bp) (mor _ _)
  change Terrain.Climate (d.epoch.inn i) f (fun _ => t) t
  obtain ⟨t',e,c⟩ := fits.singleton.limit (U := d.epoch.inn i) (T := fun _ => t)
    (.of_forall fun _ => Set.mem_singleton t)
  rwa [Set.mem_singleton_iff.mp e] at c

private lemma backs (well : Well a s) (bp : 0 < b)
    (y : OpenYear d f (a.rate K) b w)
    (k : I → ∀ w, o.Cuts S w) :
    WaxYears d _ (s.fleck (fun _ => t) j) b (fun i => k i (w i)) ↔
      ∀ᶠ i in U.f, ∀ A z, Ticket (d.epoch.inn i) f (a.rate K) b w A z →

        let u := stayDose d t i A z
        (u.lease (s.fleck _ j)).Redeems u.U b (fun i => k i _) := by
  have h := wages (w := w) cam balm well bp
  constructor
  · intro hwax
    filter_upwards [hwax,h] with i paid ww
    intro A z ti
    exact (pass (ww A z ti) ti.eqn k).mp paid
  · intro hred
    filter_upwards [y.epic,hred,h] with i ticket redeems ww
    obtain ⟨A,z,ti⟩ := ticket
    exact (pass (ww A z ti) ti.eqn k).mpr (redeems A z ti)

/-- Wage authenticity already on an open year of a tested positive yaw,
no need even strict width. Supply here is by `Sprig.ready`. -/
theorem engage (y : OpenYear d f (a.rate K) b w)
    (bp : 0 < b) (well : Well a s) :
    Engagement d t f j (a.rate K) b w s :=
  ⟨y, wages cam balm well bp, backs cam balm well bp y⟩

end

omit [GenericKit] [VelocityKit] [Serre.Available] in
private lemma abundant_gaps {C : I → Type}
    [∀ i, Lattice (C i)] [∀ i, Ranked (C i)] [∀ i, OrderBot (C i)]
    {rent unit : I → ℝ} {M : Type} {k : M → ∀ i, C i} {v : ∀ i, C i}
    (p : ∀ i, 0 < unit i)
    (bal : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, rk (v i) ≤ (rent i + ε) * unit i)
    (upper : ∀ m, Tendsto (fun i => gap (k m i) (v i) / unit i) U.f (𝓝 0))
    (plenty : ∀ ε : ℝ, 0 < ε → ∃ R : Finset M, ∀ᶠ i in U.f,
      (rent i - ε) * unit i ≤ rk (R.sup fun m => k m i))
    (ε : ℝ) (e : 0 < ε) :
    ∃ R : Finset M, ∀ᶠ i in U.f, gap (v i) (R.sup fun m => k m i) ≤ ε * unit i := by
  have e₃ : 0 < ε/3 := by positivity
  obtain ⟨R,c⟩ := plenty _ e₃
  refine ⟨R,?_⟩
  filter_upwards [bal _ e₃, c, (tended_by R p upper).eventually_le_const e₃] with i b c g
  rw [div_le_iff₀ (p i), gap, inf_comm] at g
  rw [gap]
  linarith only [b,c,g]

include cam paid balm ab pour

/-- Any stationary clearance through a paid campaign yields
full point maturity. -/
theorem gala : Garnish d t f j a (a.rate K) r := by
  constructor
  · intro x b A n tn live pos
    have year := openYear cam.under.valid tn.load (cam.sound.pos _).le live
    refine ⟨year, fun _ well => (engage cam balm year pos well).wages,
      fun _ well => (engage cam balm year pos well).backs,
      fun s well => pour.upper cam paid tn live pos s well.2 (morning cam well), ?_⟩
    intro M p cut k wax
    have plentiful := (ab cam p cut tn live pos k wax).1
    obtain ⟨_,_,_,_,bal⟩ := paid.2
    exact abundant_gaps (U := U) (fun _ => t.unit_pos _ _)
      (bal tn live pos).1
      (fun m => pour.upper cam paid tn live pos _ (p.earns cut m)
        (morning cam ⟨p.candle cut m,p.earns cut m⟩) _ (wax m))
      plentiful
  · intro s well
    refine ⟨s.slip o t, fun tn live pos => ?_⟩
    have year := openYear cam.under.valid tn.load (cam.sound.pos _).le live
    exact Sprig.ready balm cam year pos well.1
  · obtain ⟨_,_,_,h⟩ := cam.sound.hasMint
    exact ⟨_,_,h⟩
  · exact fun p cut m => ⟨p.candle cut m,p.earns cut m⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
