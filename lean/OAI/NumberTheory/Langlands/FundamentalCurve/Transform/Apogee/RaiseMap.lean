module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Plate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction

/-! # Recipes transported across strong extension -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee

open ArithmeticIntersections Arith Extension
open scoped Ac

variable {R S : Arith} [Ambient R] [Ambient S] {P : PrimePlaces R} {Q : PrimePlaces S}
  {L : ℝ} {t : Tape P L} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {l : t.Label G} {s : Sample P G} {s' : Sample Q G}
  {g : Map R S} {hs : g.Strong} (car : hs.wireEmb.Carries s.D s'.D)

variable {X : R.N} (τ : Raise t X)

/-- Image of a recipe. -/
def Raise.map (τ : Raise t X) (Q : PrimePlaces S) (hs : g.Strong) :
    Raise (t.map g Q) (hs.neutral X) where
  p := τ.p
  v := τ.v
  used := τ.used
  n := by exact S.neutral_ofN (hs.neutral τ.n.inN)
  Z := hs.neutral τ.Z
  step := hs.neutral.map τ.step ≫ₐ (hs.neutral.mul X τ.n.inN).inv



private def coin (g : Map R S) (A) : g.Plate A (g.bundle A) := ⟨IsoA.refl _⟩

omit [Ambient R] [Ambient S] in
private theorem coin_cut (g : Map R S) (A p) : (coin g A).cut p = g.g.sub p := by
  have i : ((coin g A).g).hom = aid _ := (g.bundle A).map_aid
  unfold TMap.Plate.cut AF.subVia
  rw [i,Mor.aid_push]

omit [Ambient R] [Ambient S] in
private theorem coin_step (g : Map R S) (A B C : R.Bundle)
    (f : Mor A.obj (B.tensor C).obj) :
    (coin g A).Arrow ((coin g B).tensor (coin g C)) f
      (g.c.map f ≫ₐ (g.tc.mul B.obj C.obj).inv) := by
  change _ ≫ₐ _ ≫ₐ (aid _ ⊗ₐ aid _) = aid _ ≫ₐ _
  simp

omit [Ambient R] [Ambient S] in
private theorem coin_box (g : Map R S) (A B) (p : A.Cut) (q : B.Cut) :
    ((coin g A).tensor (coin g B)).cut (p.boxPlus q) =
      (g.g.sub p).boxPlus (g.g.sub q) := by
  unfold Sb.boxPlus
  have sup (z z') : ((coin g A).tensor (coin g B)).cut (z ⊔ z') =
      ((coin g A).tensor (coin g B)).cut z ⊔ ((coin g A).tensor (coin g B)).cut z' :=
    g.exactG.subVia_sup ..
  rw [sup,TMap.Plate.lcyl,TMap.Plate.rcyl,coin_cut,coin_cut]

  rfl

variable [T2Space G] [SecondCountableTopology G]
  [KernelAPI] [OptimizationAPI]
  (h : SlotSetup l s) (h' : SlotSetup (l.map g Q) s')
  (ker : ∀ v f, (l.map g Q).kernel v f = g.g.sub (l.kernel v f))

open Jet

include h h' ker in
theorem Raise.map_on (y : s.D.sub.sys.pred X)
    (nn : 0 ≤ τ.v) (hy : τ.On l s y) :
    (τ.map Q hs).On (l.map g Q) s' (car.emb y) := by
  have opt := h.good.optimizerLaws
  have opt' := h'.good.optimizerLaws
  have act (z : TimeGroup G) :
      g.g.sub (s.act (R.ofN X) z (s.D.sub.incl y)) =
       s'.act (S.ofN (hs.neutral X)) z (s'.D.sub.incl (car.emb y)) := by
    rw [← opt.D_eval, ← opt'.D_eval, ← hs.wireEmb_app,
      s.D.eval_incl, s'.D.eval_incl]
    exact congrArg (fun p => s'.D.sub.incl p) (car.act z y).symm
  have src := (opt.D_mem _).mp y.property
  have tgt := (opt'.D_mem _).mp (car.emb y).property
  apply (h'.good.sectionLaws.le_sections nn tgt).mpr
  have u := (h.good.sectionLaws.le_sections nn src).mp hy
  let x := (coin g (R.ofN X)).tensor (coin g (t.T τ.v))

  have rx := (coin_step g (R.ofN τ.Z) (R.ofN X) (t.T τ.v) τ.step).range
  refine Eq.mp (congrArg ((jetSource (l.map g Q)).IsSection s' τ.v (S.ofN (hs.neutral X))
    (car.emb y).val) rx) ?_
  refine u.map (k' := jetSource (l.map g Q)) (v' := τ.v) (A' := S.ofN (hs.neutral X))
    h.tape.mult_pos h'.tape.mult_pos x.cut 1 one_pos ?_ ?_
  · intro a b
    rw [one_mul]
    unfold gap
    erw [← x.cut_inf, x.rank g.rank_eq, x.rank g.rank_eq]
  · filter_upwards with f
    intro z
    change x.cut ((s.act _ z y.val).boxPlus (l.kernel τ.v (f.right z))) ≤
      (s'.act _ z (car.emb y).val).boxPlus ((l.map g Q).kernel τ.v (f.right z))
    erw [coin_box, act, ker]
    exact le_rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee
