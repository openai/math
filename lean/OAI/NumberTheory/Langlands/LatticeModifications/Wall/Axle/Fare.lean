module
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Board

/-!
# Totalization of quotes

Every point over actual time admits a Fare (not assumed unique a priori).
Fares move under nudges, and are uniquely specified on transverse samples;
this will imply compatibility and descent of tap heights.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

open AG Space Shape Scene MulOpposite

variable {R : Roster} {S : Shape R} {D : Setting R}

variable {a : Axle D S} {b : a.Float} {Z : Screen D S}

section
variable {F : FieldOver R.toGround} {C : Scene S F}
  {s : ℝ} {L : ℕ} {g : Tariff D C} {x : Z.space F.ring} {p : ℝ}
  {T : Trait S} {t : unitBall F.K} {N : Precision S}

def Fare (a : Axle D S) (Z : Screen D S) (s : ℝ) (L : ℕ) (g : Tariff D C)
    (x : Z.space F.ring) (p : ℝ) : Prop :=
  Quote Z s L g x p ∨ (¬ Shaded a Z x ∧ p = 0)

lemma Fare.toQuote (h : Fare a Z s L g x p) (shade : Shaded a Z x) :
    Quote Z s L g x p := h.resolve_right fun v => v.1 shade

lemma Fare.off (h : Fare a Z s L g x p) (watch : Watches b T L s t N g)
    (off : ¬ Shaded a Z x) : p = 0 := by
  rcases h with h|h
  · exact not_ne_iff.mp fun v => off (h.shaded watch v)
  · exact h.2

variable [CabinLaw S] [NeZero Z.level]

lemma Fare.move (h : Fare a Z s L g x p)
    (watch : Watches b T L s t N g)
    (time : core.proj R.p _ (Z.t.app x) = (t : F.ring))
    (q : S.inputs F.ring) (e : S.inputs F.ring)
    (eq : q = T.nudge N 0 (Z.t.app x) e) (α ha hq) :
    Fare a Z s L g (Z.lift q α x ha hq) p := by
  have zero := hq F.red (red_time watch.small _ time)
  rcases h with h|⟨off,rfl⟩
  · exact .inl (h.step q zero (eq.symm ▸ watch.sound _ e time) _ _ _)
  · exact .inr ⟨mt (shade_step q zero α ha hq).mp off,rfl⟩

lemma fare_exists [FlightLaw S] (high : L ≤ Z.level) (hz : Abundant S Z.level)
    (small : ‖t‖ < 1) (time : core.proj R.p _ (Z.t.app x) = (t : F.ring)) :
    ∃ p, Fare a Z s L g x p := by
  by_cases sh : Shaded a Z x
  · obtain ⟨_,_,ha⟩ := hz.arrived Z C small x time sh
    exact ⟨_,.inl (quote_of_arrived high ha)⟩
  · exact ⟨0,.inr ⟨sh,rfl⟩⟩

end

structure Ledger (b : a.Float) (L : ℕ) (T : Trait S) (h : VHeight (Z.param T)) : Prop where
  verdant : h.Verdant
  nonneg : 0 ≤ h
  support (A : ValEnv R.k) (x : Z.space A.R) (hx) :
    h A ⟨x,hx⟩ ≠ 0 → ptMap Z.base (A.center x) ∈ a.b.shade Z.level
  dry (A : ValEnv R.k) (x : Z.space A.R) (hx) (d) :
    A.center x = a.port Z d → d ∉ a.sat → h A ⟨x,hx⟩ = 0
  wet (A : ValEnv R.k) (x : Z.space A.R) (hx) (d)
      (u : b.I A.R) (z : R.meadow S.Rung A.R) :
    A.center x = a.port Z d → d ∈ a.window → A.center z = spot (zero S) →
    Z.t.app x = b.time.app u →
    Z.base.app x = (S.forget le_top).app (b.draw.app (u,z)) →
    h A ⟨x,hx⟩ = a.poly A ⟨(Z.t.app x,z),hx⟩
  paid {F : FieldOver R.toGround} {C : Scene S F} {t N s} {g : Tariff D C}
      (x : Z.space F.ring) (hx) {p} :
    Watches b T L s t N g →
    core.proj R.p _ (Z.t.app x) = (t : F.ring) →
    Fare a Z s L g x p →
    h F.naturalEnv ⟨x,hx⟩ = p

lemma Ledger.floats [CabinLaw S] [FlightLaw S] [NeZero Z.level]
    {F : FieldOver R.toGround} {C : Scene S F} {T : Trait S} {h : VHeight (Z.param T)}
    {L t N s} {g : Tariff D C}
    (ok : Ledger b L T h)
    (watch : Watches b T L s t N g) (high : L ≤ Z.level) (hz : Abundant S Z.level) :
    a.Floats t N g Z T h where
  verdant := ok.verdant
  nonneg := ok.nonneg
  support := ok.support
  pays _ _ _ _ ha := ok.paid _ _ watch ha.param (.inl (quote_of_arrived high ha))
  nudge := by
    intro x time e α ha h₁ h₂
    obtain ⟨p,hp⟩ := fare_exists (a := a) (g := g) (s := s) high hz watch.small (x := x) time
    refine Eq.trans (ok.paid _ h₁ watch (by erw [Z.t_lift]; exact time) ?_)
      (ok.paid _ h₂ watch time hp).symm
    exact hp.move watch time _ e rfl _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
