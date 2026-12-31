module
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.PilotLaws

/-!
# Tariffs on the transverse draw, uniform observer criterion
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

open AG Space Shape Scene MulOpposite

variable {R : Roster} {S : Shape R} {D : Setting R}

variable {F : FieldOver R.toGround} {C : Scene S F}
variable {a : Axle D S}

/-- Input criterion for cost alignment, one observer and nudge at a time.
All observers share the actual taps and height. The goal is that this
height pays and satisfies nudge invariance for every Observer. -/
structure Watches (b : a.Float) (T : Trait S) (L : ℕ) (s : ℝ)
    (t : unitBall F.K) (N : Precision S) (g : Tariff D C) : Prop where
  ne : t ≠ 0
  small : ‖t‖ < 1
  smul (j : R.JAll) (x : C.Strings) (d) : g (j • x) d = g x (op j • d)
  support (x : C.Framed) (d) : g x.strings d ≠ 0 →
    ∃ j : R.JAll, a.Pinned (j⁻¹ • x) (op j • d)
  agrees (x : C.Framed) (d) (u : b.I F.ring) (z : R.meadow S.Rung F.ring) (hu) :
    d ∈ a.window →
    (R.meadow S.Rung).map F.red z = zero S →
    core.proj R.p _ (b.time.app u) = (t : F.ring) →
    x.pilot.badge = a.b →
    Agrees (mixed F s L) x.data (S.full (b.draw.app (u,z))) →
    g x.strings d = a.poly F.naturalEnv ⟨(b.time.app u,z),hu⟩
  sound (v : R.Coord F.ring) (e : S.inputs F.ring) :
    core.proj R.p _ v = (t : F.ring) →
    Sound C s L (T.nudge N 0 v e)

variable {s : ℝ} {t : unitBall F.K} {L : ℕ}

lemma Float.Banks.watches {b : a.Float} {o : C.Strings} {g : Tariff D C}
    (w : b.Banks s L o t g)
    (stiff : Stiff o 1 s L)
    {T : Trait S} {N} {e} (hc : C.At (T.offset N t e))
    (hd : ∀ j (n : ℕ+), N j = some n →
      -2 * ((R.p:ℝ)^L * -s) < (n : ℕ) * -Real.log ‖t‖) :
    Watches b T L s t N g where
  ne := w.ne
  small := w.small
  smul := w.smul
  support := w.support
  agrees x d u z hu hd' hz ht hb ha := by
    obtain ⟨y, hy, hya, hyp⟩ := w.sample d u z hu hd' hz ht
    rw [← hyp]
    by_contra h
    obtain ⟨δ,hδ,hδ',hn,ho⟩ := w.test x y d d
      ⟨by rw [hb],hd'⟩ ⟨by rw [hy],hd'⟩ h
    exact hn (stiff y x (.refl _ _) (hb.trans hy.symm) (ha.trans hya.symm) hδ hδ'
      (by simpa only [one_mul,crossNear_iff])).near
  sound _ e' hu := sound_deep w.ne hu T N e L hc hd e'

open _root_.CategoryTheory

def fixed (a : Axle D S) : a.Float where
  I := R.line
  time := 𝟙 _
  start := (0 : R.Coord _)
  draw := prod.snd .. ≫ a.draw

lemma fixed_ready (a : Axle D S) : a.fixed.Ready :=
  ⟨OpenImm.of_isIso (𝟙 R.line), rfl, fun _ _ _ => rfl⟩

lemma Weather.watches [FlightLaw S] {f : Tariff D (residual S F)} {g : Tariff D C}
    (w : a.Weather t s f) (good : a.Good) (stiff : Stiff (a.b.coast.radio F) a.r s L)
    (comp : a.Compatible s f g) (T : Trait S) (N : Precision S) :
    Watches a.fixed T L s t N g where
  ne := w.ne
  small := w.small
  smul := comp.smul
  support := comp.support
  agrees x d u z hu hd hz ht hb ha := by
    let p : Pilot S F :=
      ⟨a.draw.app z,a.b,by rw [← a.draw.naturality,hz,good.zero]⟩
    obtain ⟨y,ey⟩ := FlightLaw.realized (residual S F) p
    have h1 : y.pilot.badge = a.b := congrArg Pilot.badge ey
    have h2 : y.pilot.data = a.draw.app z := congrArg Pilot.data ey
    rw [← w.sample y d z _ hu hd h1 hz h2 ht]
    by_contra h
    obtain ⟨δ,hδ,hδ',hn,ho⟩ := comp.test x y d d
      ⟨by rw [hb],hd⟩ ⟨by rw [h1],hd⟩ h
    refine hn (stiff y x comp.near (hb.trans h1.symm) ?_ hδ hδ' ho)
    rw [← y.pilot_full,h2]
    exact ha
  sound _ e hu := sound_shallow comp.near w.ne w.le hu T N e L

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
