module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Arc
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.EtaleTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ArithmeticSystem

/-!
# Tangential markings of arithmetic systems

`C.TangentialMarking` marks the logarithmic sectors at zero. `T.mon V` is
inverse monodromy in these coordinates. `T.Reach V U` presents `U` as the
tangential fiber of `V` compatibly with coefficient conjugation paths.
`T.Under` expresses a change of parameter by a Möbius transformation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Filter _root_.Topology Matrix
open scoped Real

/-- Logarithmic correction for a linear-fractional change of parameter. -/
def Puiseux.tip (a : ℚ) (w : ℂ) : ℂ :=
  - Complex.log (1 + (a - 1 : ℂ) * w) / (2 * π * Complex.I)

namespace Cage

variable {H J : Hall} (C : Cage H)

open Classical in
/-- Radius: minimum of 1 and distances from zero to the nonzero
puncture sections. -/
def r (b : H.Pt) : ℝ :=
  (insert 1 (C.holes.erase 0)).inf' (Finset.insert_nonempty ..) (fun i => ‖b i‖)

/-- At sectors z within our cusp disk over x. -/
def Good (x : H.Mark) (z : ℂ) : Prop :=
  ‖Puiseux.q z‖ < C.r (H.loc x)

/-- Straight cusp parameter w. -/
def setting (x : H.Mark) (z : ℂ) : Puiseux.Setting C.B :=
  C.arc (H.loc x).toRingHom Polynomial.X z

/-- Marking along the logarithmic cover of our punctured disk.
Assignments away from Good do not matter. -/
structure TangentialMarking where
  cusp : C.cusp
  atZ : H.Mark → ℂ → C.W.Mark
  continuous : ContinuousOn (Function.uncurry atZ) {p | C.Good p.1 p.2}
  base (x z) : C.Good x z → C.baseHom.pt (C.W.loc (atZ x z)) = H.loc x
  w (x z) : C.Good x z → C.W.loc (atZ x z) C.w = Puiseux.q z

lemma lt_r_iff {b : H.Pt} {t : ℝ} :
    t < C.r b ↔ t < 1 ∧ ∀ i ∈ C.holes, i ≠ 0 → t < ‖b i‖ := by
  classical
  simp [r, Finset.lt_inf'_iff, and_comm]

lemma r_le_one (b : H.Pt) : C.r b ≤ 1 := by
  exact not_lt.mp fun h => lt_irrefl _ ((C.lt_r_iff).mp h).1

lemma r_pos (hc : C.cusp) (b : H.Pt) : 0 < C.r b := by
  rw [lt_r_iff]
  refine ⟨zero_lt_one, fun i hi hn => norm_pos_iff.mpr ?_⟩
  have u := C.sep i hi 0 hc hn
  rw [sub_zero] at u
  exact (u.map b.toRingHom).ne_zero

@[fun_prop] lemma continuous_r : Continuous C.r := by
  classical
  unfold r
  exact Continuous.finset_inf'_apply (f := fun i (b : H.Pt) => ‖b i‖) _
    (fun _ _ => (Sol.continuous_apply _).norm)

lemma disk_clear {b : H.Pt} {w : ℂ} (hn : w ≠ 0) (hw : ‖w‖ < C.r b) :
    ∀ i ∈ C.holes, w ≠ b i := by
  intro i hi
  rcases eq_or_ne i 0 with rfl | h
  · simpa
  · exact ne_of_apply_ne _ ((C.lt_r_iff.mp hw).2 i hi h).ne

lemma isOpen_good : IsOpen {p : H.Mark × ℂ | C.Good p.1 p.2} :=
  isOpen_lt (Puiseux.continuous_q.comp continuous_snd).norm
    (C.continuous_r.comp (H.loc.continuous.comp continuous_fst))

lemma eventually_good (hc : C.cusp) (x : H.Mark) :
    ∀ᶠ z in comap Complex.im atTop, C.Good x z := by
  have h : {w : ℂ | ‖w‖ < C.r (H.loc x)} ∈ 𝓝[≠] (0 : ℂ) :=
    mem_nhdsWithin_of_mem_nhds
      (continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa using C.r_pos hc (H.loc x))))
  unfold Good
  rw [Puiseux.q_eq]
  exact Function.Periodic.qParam_tendsto zero_lt_one h

lemma exists_good (hc : C.cusp) (x : H.Mark) : ∃ z, C.Good x z := by
  have := (Function.Periodic.invQParam_tendsto zero_lt_one).neBot
  exact (C.eventually_good hc x).exists

variable {C}

lemma Good.step {x z} (h : C.Good x z) : C.Good x (z + 1) := by
  rw [Good, Puiseux.q_add_one]
  exact h

namespace TangentialMarking

variable (T : C.TangentialMarking)

lemma loc_step {x z} (h : C.Good x z) :
    C.W.loc (T.atZ x z) = C.W.loc (T.atZ x (z + 1)) :=
  C.pt_ext (by rw [T.base _ _ h, T.base _ _ h.step])
    (by rw [T.w _ _ h, T.w _ _ h.step, Puiseux.q_add_one])

lemma reports {x z} (h : C.Good x z) :
    (C.setting x z).Reports (C.W.loc (T.atZ x z)).toRingHom := by
  apply C.arc_reports h
  · simpa only [Polynomial.eval_X, Sol.coe_toRingHom] using fun _ hn hw => C.disk_clear hn hw
  · exact DFunLike.congr_fun (T.base _ _ h)
  · rw [Polynomial.eval_X]
    exact T.w _ _ h

variable {p : ℕ} [Fact p.Prime] {n : Type} [DecidableEq n] [Fintype n]

/-- One-step coordinate change (inverse monodromy). -/
def mon (V : ArithmeticSystem p C.W n) : GL n ℚ :=
  V.shift _ _ (T.loc_step (C.exists_good T.cusp H.zero).choose_spec)

/-- Tangential transport compatibility. -/
structure Reach (V : ArithmeticSystem p C.W n) (U : ArithmeticSystem p H n) : Prop where
  via (x z) (hx : C.Good x z) (y w) (hy : C.Good y w) (σ : ℂ →+* ℂ)
    (hxy : ∀ a, σ (H.loc x a) = H.loc y a)
    (g : C.W.Route (C.W.loc (T.atZ x z)) (C.W.loc (T.atZ y w)))
    (hp : Puiseux.Transports (C.setting x z) (C.setting y w) σ g) :
    V.tr (T.atZ x z) (T.atZ y w) g = U.tr x y (H.via σ hxy)

end TangentialMarking

lemma conjugate_setting {x y : H.Mark} {σ : ℂ →+* ℂ}
    (hxy : ∀ a, σ (H.loc x a) = H.loc y a) (z w : ℂ) :
    Puiseux.Conjugate (C.setting x z) (C.setting y w) σ :=
  C.conjugate_arc _ _ _ hxy (Polynomial.map_X _)

variable (C)

/-- A linear fractional change of parameter. -/
structure MobiusChange (D : Cage J) (f : Pass H J) (a : ℚ) (g : Hom C.W D.W) : Prop where
  ne : a ≠ 0
  base : D.baseHom.comp g = f.toHom.comp C.baseHom
  frac : (show C.B from g.ψ D.w) * (1 + algebraMap ℚ C.B (a - 1) * C.w) = algebraMap ℚ C.B a * C.w

variable {C} {D : Cage J}

/-- Change of parameter along chosen markings of the logarithmic covers. -/
structure TangentialMarking.Under (T : C.TangentialMarking) (S : D.TangentialMarking) (f : Pass H J) (a : ℚ)
    (g : Pass C.W D.W) (l : ℂ) : Prop where
  mob : C.MobiusChange D f a g.toHom
  q : Puiseux.q l = a
  mark (x : H.Mark) : ∀ᶠ z in comap Complex.im atTop,
    g.lift (T.atZ x z) = S.atZ (f.lift x) (z + l + Puiseux.tip a (Puiseux.q z))

end Cage

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
