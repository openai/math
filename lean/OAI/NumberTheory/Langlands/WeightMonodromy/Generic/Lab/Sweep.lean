module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Lab.Flight
import OAI.NumberTheory.Langlands.SessionTurn
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Low frame and sweep
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Lab

open LinearAlgebra.Langlands

open _root_.Filter Real Panel Tile ArithmeticGeometry.Langlands.Word
open scoped Topology

variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Stock F E K}

theorem overhead (l : Lab s) :
    Tendsto (fun j => (l.S.P j).rate * Nat.card Unit * (l.p j).s) U.f (𝓝 0) := by
  apply U.infinitesimal_cls_iff.mp
  simp only [l.rate]
  growth [l.rush.T,l.rush.t,l.rush.s,l.rush.tT,l.rush.st]

namespace Flight

open ArithmeticGeometry.Langlands

variable {l : Lab s} {R : Rows (AbsGal F) K} (f : l.Flight R)

theorem framed :
    l.S.Framed (fun _ => Unit) (fun i j a => (f.tx j).top ∘ f.head i j a) := by
  obtain ⟨k, hk⟩ := R.col_frame_basis
  have late : ∀ᶠ j in U.f, (k : ℝ) ≤ (l.p j).s := by
    growth [l.rush.s]
  refine ⟨_,l.overhead,?_⟩
  filter_upwards [late] with j hj
  refine ⟨_,hk.mono (by exact_mod_cast hj),fun i a => ⟨_, ?_, (f.near i j a).col_dist⟩⟩
  funext w
  exact (reduce_red (f.stem j).xn _).symm

private theorem speeds :
    ∃ z, Tendsto (fun j => (l.S.P j).rate * (f.stem j).x) U.f (𝓝 z) ∧
      Tendsto (fun j => (l.S.P j).rate * (f.stem j).y) U.f (𝓝 z) := by
  simp only [l.rate]
  let X j := (l.p j).T⁻¹ * (f.stem j).x
  let Y j := (l.p j).T⁻¹ * (f.stem j).y
  have xs : ∀ᶠ j in U.f, X j ∈ Set.Icc (0 : ℝ) s.C :=
    Eventually.of_forall fun j => by
      have := l.tLarge j
      unfold X
      refine ⟨by positivity, ?_⟩
      rw [inv_mul_le_iff₀ (by positivity),mul_comm]
      exact (Nat.cast_le.mpr (f.stem j).xn).trans (l.can j).cost
  have hx := U.tendsto_limUnder_of_Icc xs
  have h : Tendsto (fun j => Y j - X j) U.f (𝓝 0) := by
    apply U.infinitesimal_cls_iff.mp
    simp only [X,Y,←mul_sub]
    growth [l.rush.T,l.rush.t,l.rush.tT,
      Eventually.of_forall (f:=U.f) (fun j => (f.stem j).cost),
      Eventually.of_forall (f:=U.f) (fun j => Nat.cast_le (α:=ℝ) |>.mpr (f.stem j).xy)]
  exact ⟨_,hx,by simpa only [sub_add_cancel,zero_add] using h.add hx⟩

variable [BookAPI] [Session.API]

theorem energy :
    pairing f.pool.L f.pool.L = pairing (f.data.pref f.tx) (f.data.pref f.tx) := by
  obtain ⟨z,hx,hy⟩ := f.speeds
  let C := (Nat.card R.ι:ℝ) * (absDegree K * log (resChar K).val)
  have h (n : ℕ → ℕ) (hn : Tendsto (fun j => (l.S.P j).rate * n j) U.f (𝓝 z)) :
      Tendsto (fun j => (l.S.P j).rate * log (Nat.card (Unit → R.ι → Word K (n j))))
        U.f (𝓝 (z * C)) := by
    refine (hn.mul_const C).congr' (Eventually.of_forall fun j => ?_)
    dsimp only
    rw [Nat.card_fun,show Nat.card Unit = 1 from Nat.card_unique,pow_one,Nat.card_fun,Nat.cast_pow,log_pow,log_card_word]
    unfold C
    ring
  exact (f.data.energy_pref f.ty (h _ hy)).trans (f.data.energy_pref f.tx (h _ hx)).symm

theorem ok [Session.Moves] [Session.FrameAPI] : f.pool.Ok where
  ends := f.data.ends_pref _
  neg := l.S.split_book l.w.clean f.data.mild_neg
  address := f.addr.opp
  split_addr := l.S.split_book l.w.clean f.addr.mild_full
  split_addrNeg := l.S.split_book l.w.clean f.addr.mild_neg
  domestic := f.domestic
  transverse := f.transverse
  low := by
    rw [f.energy]
    exact f.data.x_bound f.tx f.clean (fun _ => Eventually.of_forall (f.prim _)) f.framed
  twist := f.twist

end Flight

variable (l : Lab s)

abbrev Tests := l.S.Layouts l.w.Edge
abbrev g (j) (e : l.w.Edge j) := (l.br j).low e.1
abbrev h (j) (e : l.w.Edge j) := (l.br j).high e.2
abbrev weight (M : l.Tests) (j) (e) := len _ ((M j).split.block e).obj

def Wins (M : l.Tests) (P : FinPlace F → Prop) : Prop :=
  ∀ j e, 0 < l.weight M j e →
    Prize s.R s.k P (l.p j) (l.n j) (l.g j e) (l.h j e)

theorem dark : ∃ M, l.w.Option M ∧ l.Wins M (fun v => ¬ s.P v) := by
  choose M hm w using fun j => (l.br j).negative
  exact ⟨M,Eventually.of_forall hm,w⟩

variable [BookAPI]

theorem idle {M : l.Tests} {j e} (hw : ¬ 0 < l.weight M j e) (x) :
    l.S.localBook M j e x = 0 := by
  have hw' := le_antisymm (not_lt.mp hw) ((len _).nonneg _)
  rw [←dist_eq_zero,←sq_eq_zero_iff,Book.dist_zero_sq]
  unfold Session.localBook
  rw [book_rate,show len _ _ = 0 from hw',zero_mul,zero_mul]

variable [Session.API]

private theorem same {M : l.Tests} (hm : l.S.Clean M)
    {x y : ∀ j, l.w.Edge j → BookPoint (l.Ω j)} (hx : l.S.Calm x) (hy : l.S.Calm y)
    (hw : ∀ j e, 0 < l.weight M j e → x j e = y j e) :
    l.S.eval M x = l.S.eval M y := by
  have ht := l.S.spec.dist_add hm hx l.S.calm_zero hy
  rw [l.S.eval_zero hm,coneAdd_zero] at ht
  rw [←dist_eq_zero,←sq_eq_zero_iff]
  refine tendsto_nhds_unique ?_ (tendsto_const_nhds (f:=U.f))
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  apply Finset.sum_eq_zero
  intro e _
  by_cases w : 0 < l.weight M j e
  · simp [hw j e w]
  · simp [l.idle w]

theorem bright [Session.FrameAPI] :
    ∃ ms, l.num.pool.Frame ms ∧ ∀ i, l.Wins (ms i) s.P := by
  classical
  choose r basis m opts close using fun j => (l.br j).positive
  let ms (i : s.R.ι) : l.Tests := fun j => m j i
  have o (i) : l.w.Option (ms i) := Eventually.of_forall fun j => opts j i
  have c (i) := (o i).clean
  let v (i j e) := if 0 < l.weight (ms i) j e then l.h j e else r j i
  let t (i j e) := redVec (l.n j) (s.R.row (v i j e))
  let f := l.num
  have prim (i) : ∀ᶠ j in U.f, ∀ e, PrimitiveVec ((f.ty j).tail ∘ t i j e) :=
    Eventually.of_forall fun _ _ => (s.R.primitive_row _ _).map _
  have b : l.S.Framed (fun _ => Unit) (fun i j e => (f.ty j).tail ∘ t i j e) := by
    refine ⟨_,l.overhead,Eventually.of_forall fun j =>
      ⟨_,basis j,fun i e => ⟨s.R.row (v i j e), ?_, ?_⟩⟩⟩
    · funext a
      exact (reduce_red (Nat.sub_le ..) _).symm
    · dsimp only [v]
      split
      · next w => exact (close j i e w).2.1.row_dist
      · rw [Function.comp_apply,dist_self]
        positivity
  have e : (fun i => l.num.pool.y (ms i)) = fun i => f.data.y f.ty (ms i) (t i) := by
    funext i
    refine l.same (c i) f.data.calm_point f.data.calm_point ?_
    intro j a w
    dsimp only [t,v]
    rw [ite_eq_left w]
    rfl
  refine ⟨ms,⟨o,?_,?_⟩,fun i j a w => (close j i a w).1⟩
  · rw [e]; exact f.data.y_support _ c prim b
  · rw [e]; exact f.data.y_bound _ c prim b

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Lab
