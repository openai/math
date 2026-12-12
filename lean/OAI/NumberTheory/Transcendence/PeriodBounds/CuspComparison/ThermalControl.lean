module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.PhaseDistance
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.BandReadings

/-! # Hulls of hot refinements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

variable {A : Arena} {t : Therm} {X Y S R : Type}
    [Alphabet X] [Alphabet Y]

/-- Built from readings that include the given statistic in their hot reading. -/
def Lit (t : Therm) (g : X → S) (a : A X) : Prop :=
  a ∈ diskHull {b | ∃ (Z : Type) (f : X → Z), Refines f g ∧ b = reread A t.l t.u f}

namespace Lit

variable {g : X → S} {h : Y → R} {a : A X} {b : A Y}

lemma of {f : X → R} (r : Refines f g) : Lit t g (reread A t.l t.u f) :=
  fun _ _ _ _ G => G ⟨_, f, r, rfl⟩

lemma hot (g : X → S) : Lit t g (A.anchor X t.u) := by
  rw [← reread_id t.le]
  exact of .id

lemma mono (ha : Lit t g a) {f : X → R} (r : Refines g f) : Lit t f a := by
  intro _ c v w G
  apply ha _ c v w
  rintro _ ⟨_,p,hp,rfl⟩
  exact G ⟨_, p, hp.trans r, rfl⟩

lemma map (ha : Lit t g a) {φ : A X → A Y}
    (e : Isometry φ) (p : WMap φ)
    (lift : ∀ {Z : Type} (f : X → Z), Refines f g → Lit t h (φ (reread A t.l t.u f))) :
    Lit t h (φ a) := by
  intro s c v w G
  refine ha (φ ⁻¹' s) (c.preimage e.continuous) ?_ ?_ ?_
  · intro x hx y hy u
    rw [Set.mem_preimage, e.map_chord]
    exact v hx hy u
  · intro q hq
    rw [Set.mem_preimage, p.map q ⟨_,p.continuous.comp q.continuous⟩ (fun _ => rfl)]
    exact w _ hq
  · rintro _ ⟨Z,f,r,rfl⟩
    exact lift f r _ c v w G

lemma perm (ha : Lit t g a) (e : X ≃ Y) (r : Refines g (h ∘ e)) :
    Lit t h (run e a) := by
  apply ha.map (isometry_run _) (PreservesInterpolation.wMap_run _)
  intro Z f p
  rw [run_reread t.le]
  apply of
  intro y y' q
  simpa using r (p (show f (e.symm y) = f (e.symm y') from q))

lemma pack (ha : Lit t g a) (hb : Lit t h b) :
    Lit t (Prod.map g h) (a ⊠ b) := by
  refine ha.map (isometry_pack_right _) ⟨(isometry_pack_right _).continuous, ?_⟩ ?_
  · intro u w huv
    simpa using PreservesInterpolation.wMap_pack.map u (ContinuousMap.const _ b) w huv
  intro Z f p
  refine hb.map (isometry_pack_left _) ⟨(isometry_pack_left _).continuous, ?_⟩ ?_
  · intro u w huv
    simpa using PreservesInterpolation.wMap_pack.map (ContinuousMap.const _ (reread A t.l t.u f)) u w huv
  intro T f' p'
  rw [reread_pack t.le]
  apply of
  exact fun _ _ h => Prod.ext (p (congrArg Prod.fst h)) (p' (congrArg Prod.snd h))

end Lit

namespace Meter.Laws

variable [Fold A] {m : Meter A} {k : ℝ} {toll : ℝ → ℝ}
    (h : Laws m k toll)
include h

omit [Alphabet X] in
lemma convex_fee (u : ℝ) (p : X → Y → ℂ) (d : ℝ) :
    Geoconvex {a | m.fee u a p ≤ d} := by
  rintro x hx y hy t
  have z := h.chord_le u u x y p t
  rw [show (1 - (t:ℝ)) * u + t * u = u by ring] at z
  exact z.trans ((add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr t.2.2))
    (mul_le_mul_of_nonneg_left hy t.2.1)).trans_eq (by ring))

lemma shine {u : ℝ} {p : X → Y → ℂ} {d : ℝ}
    {g : X → S} {a : A X} (ha : Lit t g a)
    (G : ∀ {Z : Type} (f : X → Z), Refines f g → m.fee u (reread A t.l t.u f) p ≤ d) :
    m.fee u a p ≤ d := by
  refine ha _ (isClosed_le (h.fee_continuous u p) continuous_const) (h.convex_fee u p d) ?_ ?_
  · intro q hq
    apply (h.center_le ..).trans
    simpa using integral_mono (loop_integrable ((h.fee_continuous u p).comp q.continuous))
      (integrable_const d) hq
  · rintro _ ⟨_,f,r,rfl⟩
    exact G f r

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation

lemma bill {a : A X} {g : X → S} (ha : Lit t g a)
    (p : X → Y → ℂ) (z : X → R) (r : Refines (fun x => (z x, g x)) p) :
    m.fee t.u a p ≤ gauge p + 2 * t.width * √((unif X).CE z g) := by
  apply h.shine ha
  intro Z f s
  let b := reread A t.l t.u (fun x => (z x, f x))
  refine (h.lip _ _ b _).trans (add_le_add ?_ ?_)
  · apply h.read_hot t.le
    exact (.trans (.pair .fst (.trans .snd s)) r)
  rw [mul_assoc, dist_comm, ← Real.sqrt_sq dist_nonneg, dist_reread t.le .snd,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sub_nonneg.mpr t.le)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (Law.CE_anti s.reads)) (sub_nonneg.mpr t.le)) (by norm_num)

lemma invoice {a : A X} {g : X → S} (ha : Lit t g a)
    (p : X → Y → ℂ) (z : Y → R) (r : ∀ x, Refines z (p x)) :
    m.fee t.u a p ≤ gauge p + 4 * t.width * √(shannon z) := by
  apply h.shine ha
  intro Z f _
  simpa [Therm.width, abs_of_nonneg (sub_nonneg.mpr t.le)] using h.read_ghost t.u t.le f z p r

end Meter.Laws
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
