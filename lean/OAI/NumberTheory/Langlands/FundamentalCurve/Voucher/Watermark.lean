module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.GlazingCross
public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Stain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.SpecAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalSample
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalCorridor
import OAI.NumberTheory.Langlands.Profile.TranslateCont
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-! # Local rule on the renewed tape -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

open Place
open Filter Topology
variable {I : Type} {U : UFrame I} {k : Kit l m} {B : Batch I k}
variable {T : Arith} {Q : PrimePlaces T} {a : Passage U (fun _ => R) T}
variable [GoodModelAPI]

abbrev Batch.ink (B : Batch I k) (p : Nat.Primes) (A : Box L) (w x y : ℝ)
    (f : Profile G) (i) :=
  P.sp p x y (B.wall A w i) (B.fog A w f i)

namespace Scene

variable (s : Scene B a Q)
variable {p q : Nat.Primes} {u v w : ℝ} {A C D : Box L}
variable [LimitSpecAPI]

variable {x y : ℝ} {j : ℤ} {E : Set G}

lemma ink (hp : p ∈ m.retained) (A : Box L) (w x y) (h : MeasurableSet E) :
    (s.window p).win (s.wall A w) x y (B.ink p A w x y (A.bar h.compl)) =
      s.label.spCell p A w x y E := by
  have := k.motion.places.spec hp
  have := s.valid.places.spec (s.uses.symm ▸ k.subset hp)
  rw [Tape.Label.spCell, s.cell _ _ h]
  exact LimitSpecAPI.tight (s.window p) (fun _ => P.spec p) (Q.spec p)
    _ (s.stain_spec ..) (s.toLive.fog_tight _ _ _) x y

lemma separate (hp : p ∈ m.retained) (A : Box L) (w x y) (h : MeasurableSet E) :
    s.label.spCell p A w x y E ⊓ s.label.spCell p A w x y Eᶜ = ⊥ := by
  rw [← s.ink hp _ _ _ _ h, ← s.ink hp _ _ _ _ h.compl, ← PlaceBridge.win_inf]
  exact ((s.window p).win_congr (s.wall A w)
    (.of_forall fun i => (B.q i).bar_disjoint hp x y A _ h)).trans
      ((s.window p).win_bot _)

omit [GoodModelAPI] [LimitSpecAPI] in
private lemma pullMeas (h : MeasurableSet E) (z : G) :
    MeasurableSet ((· * z) ⁻¹' E) :=
  h.preimage (continuous_id.mul continuous_const).measurable

omit [GoodModelAPI] [LimitSpecAPI] in
private lemma continuous_bar (A : Box L) (h : MeasurableSet E) :
    Continuous fun z => A.bar (pullMeas h z).compl := by
  have : Continuous fun z : G => (A.bar h.compl).right (1,z⁻¹) :=
    Profile.continuous_right continuous_const (continuous_const.prodMk continuous_inv)
  refine this.congr fun z => ?_
  ext t
  change A.bar h.compl (t * (1,z⁻¹)⁻¹) = _
  rw [Box.bar_apply, Box.bar_apply]
  split_ifs <;> simp_all

omit [GoodModelAPI] [LimitSpecAPI] in
private lemma blur [EvalRank] (hp : p ∈ m.retained) (h : Cross p j A C x y)
    (w : ℝ) (me : MeasurableSet E) (f : Profile G) (i) (e : P.Eval p) :
    e.len (((B.q i).cross p A C _ x y).push (B.ink p A w x y f i) ⊔
      B.ink p C w x y (C.bar me.compl) i).obj -
      e.len (B.ink p C w x y (C.bar me.compl) i).obj ≤
      width x y * ((B.X i).rank * dist f (A.bar (pullMeas me (m.h p e ^ j)).compl)) := by
  have := k.motion.places.spec hp
  rw [← e.gap_eq (isLocal_reduce ..)]
  refine (e.gap_triangle (isLocal_reduce ..) _ _ _).trans
    ((add_le_add ?_ ((B.q i).bar_cross hp h _ e me (pullMeas me _) rfl)).trans (add_zero _).le)
  exact (e.gap_push (isLocal_reduce ..) (isLocal_reduce ..) ..).trans
    ((e.gap_reduce_le (P.spec p) ..).trans
      (mul_le_mul_of_nonneg_left ((gap_le_rdist ..).trans
        (((B.q i).glazing ..).toIsKernel.rdist_le ..)) (le_max_right ..)))

variable [SampleAPI] [EvalMPAPI] [EvalRank]

lemma watermark {f : Map R T} (d : Diagonal a f)
    (hp : p ∈ m.retained) :
    s.label.LocalAt p (fun e => m.h p (f.eval _ _ e)) where
  disjoint A w _ _ _ _ me := s.separate hp _ _ _ _ me
  cross {j A C} w {x y E} e h me := by
    obtain ⟨r⟩ := SampleAPI.sample (s.window p) e
    let z := m.h p (f.eval (P.place p) (Q.place p) e) ^ j
    let g (z) := A.bar (pullMeas me z).compl
    have tz : Tendsto (fun c => m.h p c.2 ^ j) r.V.f (𝓝 z) :=
      (((k.motion.continuous hp).tendsto _).comp (r.toDiagonal d)).zpow ..
    have tg : Tendsto (fun c => width x y * ((B.X c.1).rank * dist (g z) (g (m.h p c.2 ^ j))))
        r.V.f (𝓝 0) := by
      have tt := ((s.toLive.rank.comp r.proj).mul
        ((tendsto_const_nhds (x := g z)).dist (((continuous_bar A me).tendsto z).comp tz))).const_mul
          (width x y)
      simpa only [Function.comp_def, g, dist_self, mul_zero] using tt
    dsimp only
    rw [← sub_eq_zero]
    apply le_antisymm
    · rw [← s.cross, ← s.ink hp _ _ _ _ me, ← s.ink hp _ _ _ _ (pullMeas me z),
        ← PlaceBridge.win_push, ← PlaceBridge.win_sup]
      exact le_of_tendsto_of_tendsto' ((r.len ..).sub (r.len ..)) tg
        (fun c => blur hp h w me (g z) c.1 c.2)
    · rw [← e.gap_eq (isLocal_reduce ..)]
      exact e.gap_nonneg (isLocal_reduce ..) ..

end Scene
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
