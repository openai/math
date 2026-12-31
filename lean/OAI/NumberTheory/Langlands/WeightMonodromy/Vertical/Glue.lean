module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Spread
public import OAI.NumberTheory.Langlands.VerticalTower
public import OAI.NumberTheory.Langlands.DiscriminantBound
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.API
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Result
import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Site.Carnival

/-!
# Obtaining vertical scenes with spread

This is relative to the incidence, restriction and discriminant separators.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vertical
open Restr Incidence Season _root_.Filter
open Real (log)

section Spread
variable {G L K V W : Type} [Group G] [Group L] [Group K]
  [Finite L] [Fintype W]
  {C : Ac} [Abel C] {X : C}
  {b : Board G V} {k : ℕ} {c : ℝ} {n : ℕ}
  {P : Route W L} {d : Deck G L K} {s : V → ℝ} {ℓ : Length C ℝ} {a : Atlas L (Sb X)}

theorem spread (f : Festival b k c n P d s ℓ a) (hb : Billable b n P d)
    (ok : ∀ v ∈ b.tests, 0 < s v ∧ s v + 1 ≤ c ∧ ∃ j : ℕ, s v = j * b.logQ v)
    {ε : ℝ} (he : 0 < ε) :
    f.scene.Spread (3*c + 3*c/ε) ε := by
  intro v y t w hv hy hw hty htn U δ hδ hδ' hm ι _ g
  obtain ⟨e, h⟩ := hb U t w
  obtain ⟨hs, hc, j, hj⟩ := ok v hv
  have hz (z) (hz : |z-t| + c ≤ w) : z ∈ window n := by
    obtain ⟨hl, hu⟩ := abs_le.mp (show |z-t| ≤ w by linarith only [hz, hc, hs])
    constructor <;> linarith only [hl, hu, hty, htn, hy.1]
  obtain ⟨l, h', hnear, hfee⟩ := h.select hs (by linarith only [hc] : s v ≤ c) he
    ⟨hδ, hδ'⟩ hw hty hm f.vol (fun z ez g h => (f.pair hv (hz z ez) g h).1) g
  refine ⟨l*j, h', _, ?_, hfee, fun i ↦ ?_⟩
  · rwa [Nat.cast_mul, mul_assoc, ← hj]
  rw [Nat.cast_mul, mul_assoc, ← hj]
  obtain ⟨N, hN, h₁, h₂, hok⟩ := f.claims hv (hz _ hnear) (g i) h'
  exact ⟨N, hN, h₁, h₂, hok _ _ (fun ho he => h.linked hs hc hnear ho he)⟩

end Spread

variable {F : Type} [Field F] [NumberField F]
    {ι : ClosureHom ℚ F}
    {cmp : ℕ → AbsGal F → AbsGal F → Prop} {T : Set (FinPlace F)}

public theorem Tower.unram (t : Tower ι cmp T) (n) :
    UnramifiedOutside (t.L n) t.bad := by
  intro v hv
  have := t.clear n v.p hv
  rwa [Clear, ← FinPlace.ratEquiv_apply, Equiv.symm_apply_apply] at this

public theorem log_rootDiscr_eq :
    log (NumberField.rootDiscr F) = PNT.logRD F := by
  have h : (0 : ℝ) < |(NumberField.discr F : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero _))
  rw [NumberField.rootDiscr_def, Int.cast_abs, Real.log_rpow h, mul_comm, PNT.logRD, div_eq_mul_inv]

variable [PNT.DiscBound]

public theorem Tower.logRD (t : Tower ι cmp T) :
    ∃ a b : ℝ, ∀ n, PNT.logRD (t.L n) ≤ a * (n + 1) + b := by
  obtain ⟨a, -, h⟩ := t.growth
  exact ⟨a, _, fun n ↦ (PNT.DiscBound.upper (t.unram n)).trans
    (add_le_add_left (h n) _)⟩

theorem Tower.eventually_disc (t : Tower ι cmp T) :
    ∀ᶠ n in atTop, log (NumberField.rootDiscr (t.L n)) ≤ (scale n).R := by
  obtain ⟨a, b, h⟩ := t.logRD
  exact (Tower.beats_linear a b).mono fun n hn => by
    rw [log_rootDiscr_eq]
    exact (h n).trans hn

public theorem Tower.rich (R : RestrictionThm) (I : IncidenceTheorem) (t : Tower ι cmp T) :
    (galBoard cmp T).RichSpread := by
  obtain ⟨b, hb, restr⟩ := R
  obtain ⟨c, inc⟩ := I
  intro k
  refine ⟨t.cap k, t.cap_pos k, fun ε hε => ⟨3*t.cap k + 3*t.cap k/ε, ?_⟩⟩
  filter_upwards [t.eventually_late k, t.eventually_ready c b, t.eventually_disc]
    with n hn he hd
  intro Ω _ _ rate hr
  obtain ⟨p⟩ := restr (t.req n) he.request Ω rate hr
  have hw := inc.full he p.valid p.bounded hd
  obtain ⟨z⟩ := (hn.arena hw.toGood).exists_site p.valid
    (by change (1:ℝ) / 16 ≤ 1/10; norm_num) hw
  obtain ⟨f⟩ := z.festival
  refine ⟨{
    C := p.C
    D := p.D
    X := _
    scene := f.scene
    single := z.single f
    multi := z.multi f
    panel := p.panel
  }, p.rate_eq, ?_⟩
  exact spread f hn.billable (fun v hv =>
    ⟨(hn.span hv).pos, t.cap_width k hv, t.multiple k hv⟩) hε

public theorem api_of (R : RestrictionThm) (I : IncidenceTheorem) : API := by
  constructor
  intro F K K' _ _ _ _ _ _ _ _ r s T h h' k
  obtain ⟨t⟩ := Fit.tower (ClosureHom.of (algebraMap ℚ F)) h h'
  obtain ⟨c, hc, hd⟩ := t.rich R I k
  obtain ⟨_, he⟩ := hd 1 zero_lt_one
  refine ⟨c, hc, he.mono fun n hn Ω _ _ a ha ↦ ?_⟩
  obtain ⟨z, hz, -⟩ := hn Ω a ha
  exact ⟨z, hz⟩

public theorem spreadAPI_of (R : RestrictionThm) (I : IncidenceTheorem) : SpreadAPI := by
  constructor
  intro F K _ _ _ _ _ r T h
  obtain ⟨t⟩ := Fit.tower (ClosureHom.of (algebraMap ℚ F)) h h
  simpa only [and_self] using t.rich R I

end OAI.NumberTheory.Langlands.WeightMonodromy.Vertical
