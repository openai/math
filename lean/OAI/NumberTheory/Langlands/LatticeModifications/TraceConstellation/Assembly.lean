module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceConstellation.Alignment.Path
public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.BuoyAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceConstellation.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Heart
import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Twinkle

/-! # All lit stations admit constellations -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceConstellation

open _root_.CategoryTheory _root_.OAI.NumberTheory.Langlands.LatticeModifications.Union Supply PIT Emission Oriel ArithmeticIntersections Arith Solo Moray Wall Filigree KH Stern

set_option autoImplicit false

-- Control projection defeq cost on nested categories
set_option backward.isDefEq.lazyProjDelta false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} [Serre.Available.{0}]
  {P : Pulp W} {I : Type} {s : Foyer P I}
  (c : Seal.Mode)
  [EyeYear.Atlas] {b : Ribbon P.out S} {y : ℚ}

omit [Serre.Available] [EyeYear.Atlas] [HaveSun] [GenericKit] [Wires.ExtensionKit]
  [VelocityKit] in
private lemma brow_eq {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} (t : XP.Narrow x) (m : T.Records) (z) (G a) :
    XP.brow t m z = (t.duo G a m).hi z :=
  rfl

private lemma beacon (h : s.Beacon b) (hy : 0 ≤ y) :
    Stable s.U s.G s.m c (s.badge b y) := by
  obtain ⟨a,hb⟩ := h
  rw [Foyer.badge, brow_eq _ _ _ s.G a]
  exact Stable.brow hb hy

variable [BuoyAPI] (lit : ∃ b, s.Beacon b)
include lit

lemma slit (h : Allowed s b y) (d : ℝ) :
    Stable s.U s.G s.m c (s.slit b y d) := by
  classical
  obtain ⟨b',_,hb⟩ := lit
  have B := BuoyAPI.active hb c
  have R : Stable s.U s.G s.m c (s.badge b y) := by
    rcases h with ⟨hy,rfl | l | ⟨_,o,a,p,rfl⟩⟩
    · rw [s.badge_zero b b']
      exact beacon c ⟨_,hb⟩ hy
    · exact beacon c l hy
    refine Stable.twin B ?_ (p.joint_badge hy a)
    induction a using Finset.induction_on with
    | empty => exact Stable.top B
    | @insert i a _ ih =>
      rw [meet_insert]
      exact Stable.inf B (beacon c (p.beacon i) hy) ih
  exact Stable.push B R (.of_forall (slit_compat _ _ _ _))

lemma assembly [SnapLaw] (ch : CommonHearts) : Constellation s c := by
  have l := lit
  obtain ⟨_,_,hb⟩ := l
  exact {
    match_all := by
      intro w v ew er
      obtain ⟨i,k⟩ := Alignment.exists_of_equal (c := c) (w := w) (v := v)
        hb.choose_spec.age ew er
      exact ⟨i,fun h => fun f => k (slit c lit h _) f⟩
    rate_one := fun h => EyeYear.rate_one h
    unique := fun hf hg => ch.rigid hb hf hg }

end OAI.NumberTheory.Langlands.LatticeModifications.TraceConstellation
