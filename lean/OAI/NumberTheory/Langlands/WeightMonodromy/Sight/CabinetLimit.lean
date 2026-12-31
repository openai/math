module

public import OAI.NumberTheory.Langlands.Cabinet
public import OAI.NumberTheory.Langlands.EN.Screen.ScreenLimit
public import OAI.NumberTheory.Langlands.EN.FixedBay
public import OAI.NumberTheory.Langlands.EN.UltraAPI
import OAI.NumberTheory.Langlands.UnscaledBTWindows
import OAI.NumberTheory.Langlands.EN.ReadLine
import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.ProbeLimit

/-!
# Unscaled passive cabinet limits

The page mark formula transfers exactly: see
`BTProb.Limit.winLimConst_ge_rayFlag`. The key formula is simply a clip,
and so even weak screen convergence suffices. No probe law needed here.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open EN _root_.Filter ArithmeticGeometry.Langlands.Adic ProbabilityTheory

namespace Cabinet

variable [Env] {Ω : Type} [Finite Ω] [Nonempty Ω] {p : ℕ} [Fact p.Prime]
  {ρ : ℝ} (C : Cabinet Ω p ρ)

lemma displacement_line (a) {B} (q : Piece (.ofFinite Ω) B) :
    displacement 0 (C.screen.line a q 1) =
      gaussianReal 0 (√(ρ * logCard B) ^ 2).toNNReal := by
  rw [Screen.line, (C.solid.normal ..).gaussian]
  have e := dist_readLine C.G q (a.time 1) 0
  rw [readLine_zero, sub_zero, C.rate] at e
  rw [e]
  cases a <;> simp [Polarity.time]

variable {I : Type} {U : UFrame I}

abbrev one : ULScale I := ⟨1, 1, fun _ => zero_lt_one, fun _ => zero_lt_one⟩

variable {C} {Cs : I → Cabinet Ω p ρ}

lemma of_rep (sm : SmoothingAPI.{0})
    (L : GeoUL U.fixedLens one (fun i => (Cs i).G) C.G)
    (H : BTProb.Limit U 1 (fun i => (Cs i).X) C.X)
    (hs : Screen.Limit L H (fun i => (Cs i).screen) C.screen)
    (hk : Screen.Keys.Limit H (fun i => (Cs i).keys) C.keys)
    (hr : ∀ {d : Drift p} (k : Probe Ω d) (x t),
      L.Rep (fun i => (Cs i).ray k x t) (C.ray k x t)) :
    Nonempty (C.Limit U Cs) := by
  exact ⟨{
    lim := H.winLimConst
    surj := H.winLimConst_surjective
    pref w a := H.winLimConst_clip w (H.shift_const H.zero a)
    layer a v x := H.winLimConst_clip v (H.shift_const (H.rep_winLimConst _ x) (-a))
    pull e w x := H.winLimConst_eq w (hk.rep ⟨e.symm, trivial⟩ (H.rep_winLimConst w x))
    key {_} k x w {t} _ a :=
      H.winLimConst_clip w (H.shift_const (hs.view (hr k x (t*w.val))) _)
    mark {z t w x} m := by
      obtain ⟨a, B, q, rfl, rfl⟩ := m
      refine ⟨_, ?_, fun i => (Cs i).mark a q t w⟩
      refine H.winLimConst_ge_rayFlag w sm (fun i => (Cs i).screen.line a q)
        (C.screen.line a q) (fun i => (Cs i).solid.isBTRay ..) (C.solid.isBTRay ..)
        (fun b _ => ?_) (fun i => ?_) t

      · have ha : L.Rep (fun i => anchor (Cs i).G B (a.time b))
            (anchor C.G B (a.time b)) :=
          L.anchorAt _ (by simp)
        have hf : L.Rep (fun i => anchor (Cs i).G B (a.time b) ⊗ₑ 0)
            (anchor C.G B (a.time b) ⊗ₑ (0 : State C.G q.rest)) :=
          ha.tens (L.zeroAt (U.fixedLens.base q.rest))
        exact hs.view (hf.push_const q.coord.symm)
      · rw [displacement_line, displacement_line]
  }⟩

end Cabinet

public theorem cabinetAPI [UltraResults] [BTProb.HasLimits] [Screen.LimitTheory]
    [FixedBayTheorem] (sm : SmoothingAPI.{0}) : CabinetAPI := by
  constructor
  intro _ Ω _ _ p _ ρ I U _ Cs
  obtain ⟨G, ⟨L⟩⟩ := UltraResults.geo U.fixedLens Cabinet.one (fun i => (Cs i).G)
    (fun A => ⟨ρ * logCard A, .of_forall fun i => by
      change (Cs i).G.rate A / 1 ≤ _
      rw [div_one, (Cs i).rate]⟩)
  let := L.control
  let := L.split
  have rateLimit (A) : G.rate A = ρ * logCard A :=
    tendsto_nhds_unique (L.rate A)
      (tendsto_const_nhds.congr fun i => by
        change _ = (Cs i).G.rate A / 1
        rw [div_one, (Cs i).rate])
  obtain ⟨X, ⟨H⟩⟩ := BTProb.HasLimits.hasLimit U 1 (fun i => (Cs i).X)
  obtain ⟨screen, solid, hscreen, hkeys⟩ := Screen.LimitTheory.fixed L H
    (by simp [ULScale.D])
    (fun i => (Cs i).screen) (fun i => (Cs i).solid)
  obtain ⟨keys, hkeys⟩ := hkeys (fun i => (Cs i).keys)
  let B : FixedBay U Cabinet.one := { Gs := fun i => (Cs i).G, G := G, L := L }
  obtain ⟨chip, hchip⟩ := exists_chip_limit B (fun i => (Cs i).chip)
  let C : Cabinet Ω p ρ := { G, X, rate := rateLimit, chip, screen, keys, solid }

  refine ⟨C, Cabinet.of_rep sm L H hscreen hkeys (fun k x t => ?_)⟩
  have e (i) : (k.zoom 1).ray ((Cs i).chip _) x (t * 1) = (Cs i).ray k x t := by
    rw [Probe.zoom_one, mul_one]
    rfl
  rw [← funext e]
  exact hchip k x t

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
