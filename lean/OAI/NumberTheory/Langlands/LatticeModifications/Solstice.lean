module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kindling
public import OAI.NumberTheory.Langlands.LatticeModifications.Aurora

/-!
# Horizontal logins at paid stations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches

open PIT Supply Emission Probe Lab

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I}
  {T : Theme I} {x : Years K T} {p : ∀ i, Lamp (x i).bench}
  {F G : Face} {a : ℚ} {m n : T.Records} {b : x.Buttons} {s : ℕ → ℕ}
  {t : Torches x p} {d : Deck U}

variable [Serre.Available.{0}] [Service] [SwitchgearAPI]

lemma Backed.awake (g : t.Backed U F a m b s) :
    (t.bill U F a m).Awake (((t.office F a m).lease (m.station U F)).pass false) :=
  g.life.sent.awake g.exterior g.life.polished.toProduction

namespace Wide

variable {t : Narrow x} {u : ∀ i, (p i).Shade (x i).lamp}
  (h : t.Backed U F a m b s) (g : (t.wide u).Backed U F a m b s)
  (sound : ∀ᶠ i in U.f, (u i).Sound)
include h g sound

variable [HarborCore] [OpenWater] [LoginLaw]

lemma welcome :
    Nonempty (Welcome (R := (x.machine m).R) (t.bill U F a m)
      ((t.wide u).bill U F a m) (.id _)) := by
  have noon : Gantry.Noon (m.station U F) (head F a) (head F a)
      (t.office F a m) ((t.wide u).office F a m) (.id _) :=
    ⟨h.fueled.regular, g.fueled.regular, rfl, _, sound, fun _ _ _ =>
      (wide_agrees t u h.choose_spec.lit.pledge.flat sound).cuts _⟩
  exact ⟨⟨_, _, ((LoginLaw.logins ..).noon noon).some, le_rfl, le_rfl,
    fun _ _ e => e, h.awake⟩⟩

lemma lift [CanvasLaw] [CastLaw] [Test.RFLaw] [Forge.DialLaw] :
    ∀ z, widenLift F a m t z u U := by
  apply widen_pair h g
  intro σ _ d _ A v w
  have va := v.loaded h.life.polished.toSetup
  have wa := w.loaded g.life.polished.toSetup
  have s : Slider (R := (x.machine m).R) (t.bill U F a m) ((t.wide u).bill U F a m)
      (.id _) (.id _) A A :=
    ⟨⟨.of_forall (fun _ => .refl ..), fun _ => rfl, fun {_ _} _ =>
        ⟨rfl,rfl,va.holds_seed _,va.holds_seed _, .of_forall fun _ _ _ _ => Car.Twin.refl _⟩⟩,
     rfl, ⟨fun _ => rfl, fun _ => .of_forall fun _ _ _ _ => Car.Twin.refl _⟩, fun _ => rfl⟩
  have k := (welcome h g sound).some.faired s h.basic g.basic va wa 1 1
  rw [div_one] at k
  exact k

end Wide

end OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate

variable {I : Type} {M : Machine I} {R : M.Revision} {p : Lamps M}
    {P : Plate p} {Q : Plate (M := M.revise R) p} {s : Station I}

lemma alike_of_agree {w} (h : OrdLE s w P P) (k : s.TwinCover M R)
    (eq : ∀ᶠ i in s.U.f, ∀ A : Supply.Tokens, A ⊆ (s.K i).tokens → A.Fits s.F → A.Plain →
      HEq (P.cut i A) (Q.cut i A)) :
    P.Alike (R := R) Q s w := by
  let V := Q.retake (M := M)
  have same (A m) (d : OrdMark s w A m) : ∀ᶠ i in s.U.f, P.cut i (A i) = V.cut i (A i) := by
    filter_upwards [eq,d.allowed.valid,d.allowed.fits,d.plain,k] with i e v f b z
    have obj : (M.revise R).V i (A i) = M.V i (A i) := (z.obj (Housed.deg v)).symm
    simp only [V, retake, cut, dite_eq_left obj]
    exact eq_of_heq ((e _ v f b).trans (eqRec_heq obj _).symm)
  change OrdLE s w P V ∧ OrdLE s w V P
  constructor <;> intro A m d
  all_goals
    have a := h A m d
    unfold Ble Small at a ⊢
    exact a.congr' ((same A m d).mono fun i e => by simp only [e])

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches

open PIT Supply Emission

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I}
  {T : Theme I} {x : Years K T} {p : ∀ i, Lamp (x i).bench}
  {F G : Face} {a : ℚ} {m n : T.Records} {b : x.Buttons} {s : ℕ → ℕ}
  {t : Torches x p} {d : Deck U}

variable [Serre.Available.{0}] [Service] [SwitchgearAPI] [HarborCore] [OpenWater] [LoginLaw]

lemma pass_through (h : t.Backed U F a m b s) (g : t.Backed U F a n b s)
    (k : (x.stage U).Includes F m F n)
    (j : ∀ᶠ i in U.f, (t i).Aligns F (m i) (n i)) :
    ∃ w : Welcome (M := x.machine m) (R := (x.machine n).R) (t.bill U F a m) (t.bill U F a n) (.id _),
      w.login.af = AF.id _ := by
  have d := h.choose_spec.lit.pledge.rates
  have transit : Gantry.Transit (M := x.machine m) (R := (x.machine n).R)
      (m.station U F) (head F a) (n.station U F) (head F a) (t.office F a m)
      (t.duo F a n) (.id _) := by
    refine ⟨h.fueled.regular,g.fueled.regular,k.covers,?_⟩
    intro w y r b
    exact Plate.alike_of_agree
      (d.anti r r (show 0 ≤ y - y from sub_nonneg.mpr le_rfl) b)
      k.covers (j.mono fun _ e => e.heq y b)
  obtain ⟨L, eq⟩ := (LoginLaw.logins ..).transit transit
  exact ⟨⟨_, _, L, le_rfl, le_rfl, fun _ _ r => r, h.awake⟩, eq⟩

end OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches
