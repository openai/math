module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Lab.Sweep
public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Receipts
import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.CAT0ParallelSet
import OAI.NumberTheory.Langlands.SessionTurn

/-!
# The singleton token

The packed low point in a pool on a singleton can be read along any test
as the negative high peek.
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

private theorem single {R Ω κ ι : Type} [Unique ι] [Fintype ι] [Finite κ]
    [CommRing R] [Finite R] (e : Stripe Ω (κ → ι → R)) {r} (p : PrimitiveVec r) :
    e.line r = e.full := by
  ext w v
  rw [Stripe.line_same,Stripe.full_same]
  refine and_congr_right fun _ => ⟨?_,fun h _ => by rw [h]⟩
  intro h
  funext k
  exact (Finite.injective_iff_surjective_of_equiv (Equiv.funUnique ι R)).mpr p.surjective (h k)

namespace Flight

open Geometry.Langlands

variable {l : Lab s} {R : Rows (AbsGal F) K} (f : l.Flight R) [Unique R.ι]
  [Session.API] {M : l.Tests}

theorem frame (hm : l.w.Option M) : f.pool.Frame (fun _ => M) := by
  have ends : FlagEnds f.pool.F f.pool.N f.pool.L f.pool.J := f.data.ends_pref _
  have add : coneAdd (f.pool.y M) f.pool.L = f.pool.F := by
    refine (f.data.y_add_pref _ hm.clean (Eventually.of_forall f.prim_back)).trans ?_
    simp only [single _ (f.prim_back _ _),full_sufStripe,Reading.point_top]
    exact l.S.spec.eval_book hm.clean f.data.mild_full
  have sup : FrameSupport (fun _ : R.ι => f.pool.y M) f.pool.J :=
    frameSupport_of_stair ends.add (fun _ => by simp [add])
  exact ⟨fun _ => hm,sup,
    ends.symm.bound sup (fun _ => (f.data.parallel_y _ hm.clean).symm)⟩

def chip (j : ℕ) (e : l.w.Edge j) :=
  (f.data.e j).put ((f.ty j).peek Unit (f.back j e)).negPoint

variable [BookAPI] [Session.FrameAPI] [Session.Moves]

theorem low (hm : l.w.Option M) :
    f.pool.low = l.S.eval M f.chip := by
  rw [←f.ok.single (f.frame hm)]
  change coneAdd (f.data.y _ _ _) f.data.neg = _
  rw [Session.Register.neg,←l.S.spec.eval_book hm.clean f.data.mild_neg]
  exact l.S.eval_add hm.clean f.data.calm_point f.data.mild_neg.calm f.data.calm_negPoint
    (Eventually.of_forall fun j _ a =>
      (((l.S.P j).book a).onFactor (f.data.e j)).map_shift _ _ |>.symm)

end Flight

variable (l : Lab s)

def invoice (j : ℕ) (e : l.w.Edge j) : BookPoint (l.Ω j) :=
  (l.num.data.e j).put ((l.can j).invoice (l.g j e) (l.h j e))

theorem calm_invoice : l.S.Calm l.invoice :=
  l.num.data.calm_negPoint

variable [BookAPI] [Session.API] [Session.FrameAPI] [Session.Moves]

/-- The invoice score does not depend on the test. Each test
presents it along the refined layout. -/
theorem station (sp : SparsePadding.{0}) :
    ∃ z, ∀ (M : l.Tests), l.w.Option M → z = l.S.eval M l.invoice := by
  choose turn ht using fun j a => s.swivel (l.n j) (l.cyc.data.e j)
    (l.num.data.e j) (l.can j).cyc.yn ((l.br j).low a)
  refine ⟨l.S.turn l.w.target turn l.cyc.pool.low, fun M hm => ?_⟩
  let : Unique (lamp F K s.k).ι := inferInstanceAs (Unique Unit)
  have ch : l.S.Calm l.cyc.chip := l.cyc.data.calm_negPoint
  erw [l.cyc.low hm, l.S.turn_refines_eval hm.clean hm.refines ch]
  have htnd : Tendsto (fun j => 200*(l.S.P j).rate*(1+34*log s.c.carry)) U.f (𝓝 0) := by
    apply U.infinitesimal_cls_iff.mp
    simp only [l.rate]
    growth [l.rush.T]
  refine l.S.eval_eq hm.clean (ch.comap _) l.calm_invoice htnd
    (Eventually.of_forall fun j e A => (ht j e.1 _ (l.sparse sp j A) _).trans ?_)
  rw [book_rate, mul_left_comm 200, ←mul_assoc _ (200*_) (1+34*log _)]
  have ha := (len _).nonneg A
  have hb : 0 ≤ (l.S.P j).rate := by rw [l.rate]; have := l.tLarge j; positivity
  gcongr
  exact word_loss_le s.c _

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Lab
