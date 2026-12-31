module

public import OAI.NumberTheory.Langlands.Law.Tableau
import OAI.NumberTheory.Langlands.Law.Panel.PanelLimit
import OAI.NumberTheory.Langlands.UFrame.BatteryLift
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-! Realization in base via panel completion. -/

public section
namespace OAI.NumberTheory.Langlands.Law.Tableau

open CategoryTheory.Langlands

open scoped Ac Topology
open Filter

variable [Serre.Available.{0}] {I : Type} {U : UFrame I} [U.CI]
  {C A : Ac.{0}} [Countable (Panel.Arr C)]
  [Abel A] [Measured A] [Tensor A] [TensorMeasured A]

local notation "R" => U.ranked fun _ => A
local notation "B" => Step U A

theorem realize (p : Tableau U C A) (Q : Panel C A)
    (h : ∀ s, ∀ ε > 0, ∀ᶠ i in U.f, Q.Near (p.val i) s ε) :
    ∃ F : AF C A, own F = observe p.top (U.rankedDiag A) := by
  -- Diagonalize stable approximate isomorphisms.
  obtain ⟨s,hs⟩ := exists_seq_tendsto (atTop (α := Finset (Panel.Arr C)))
  obtain ⟨ε,-,hp,t⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one (α := ℝ))
  obtain ⟨r,tr,d⟩ := U.diagonal (fun n => h (s n) (ε n) (hp n).1)
  obtain ⟨w,c⟩ := U.eventually_exists.mp (d.mono fun i hi =>
    Panel.Near.exists_battery (hi _ le_rfl))
  let W : B := (R).obj w ⟨_,c.mono fun _ hi => hi.1.le⟩
  have wt : len B W = 1 := tendsto_nhds_unique (U.ranked_transfers _ W)
    (tendsto_const_nhds.congr' (c.mono fun _ hi => hi.1.symm))
  let H := (U.rankedDiag A).seq (tRight W)
  let x := fun X => H (Q.obj X)
  let q := p.amp W
  have Hex : ∀ᶠ i in U.f, ∃ g : ∀ X, Mor ((x X).rep i) ((q.top X).rep i),
      (∀ X, (g X).IsIso) ∧ ∀ {X Y} (f : Mor X Y), (⟨X,Y,f⟩ : Panel.Arr C) ∈ s (r i) →
        dist ((Q.map f ▷ₐ w i) ≫ₐ g Y) (g X ≫ₐ q.arr f i) ≤ ε (r i) := by
    filter_upwards [c] with i hi
    obtain ⟨e,v⟩ := hi.2
    exact ⟨fun X => (e X).hom, fun X => (e X).hom_isIso,v⟩
  obtain ⟨g,hg⟩ := U.eventually_exists.mp Hex

  -- In-step isomorphism.
  let e (X) : IsoA (x X) (q.top X) :=
    ((R).map_isIso _ _ (hg.mono fun _ hi => hi.1 X)).iso
  have nat {X Y} (f : Mor X Y) :
      H.map (Q.map f) ≫ₐ (e Y).hom = (e X).hom ≫ₐ q.top.map f := by
    have left : (R).map (x X) (x Y) (fun i => Q.map f ▷ₐ w i) = H.map (Q.map f) :=
      ((diag U (AF.id A)).amp W).eq (Q.map f)
    have k := (U.ranked_transfers _).rk (x X) (q.top Y)
      (fun i => (Q.map f ▷ₐ w i) ≫ₐ g i Y - g i X ≫ₐ q.arr f i)
    rw [(R).map_sub,(R).map_seq _ (x Y),(R).map_seq _ (q.top X),left,q.eq] at k
    refine dist_le_zero.mp (le_of_tendsto_of_tendsto k (t.comp tr) ?_)
    filter_upwards [hg, (hs.comp tr).eventually (eventually_ge_atTop
      {(⟨_,_,f⟩ : Panel.Arr C)})] with i u v
    exact u.2 f (v (Finset.mem_singleton_self _))
  have faithful : H.Faithful := fun _ _ _ _ hy =>
    (U.rankedDiag_scales A).faithful zero_lt_one
      ((tRight_scales W).faithful (by rw [wt]; exact zero_lt_one) hy)
  obtain ⟨F,-,a⟩ := Q.lift faithful q.top e nat
  have iso : BatteryIso (F.seq (U.rankedDiag A)) p.top := ⟨W, wt, a⟩
  exact ⟨F, (observe_post F _ (j := U.rankedDiagT A) (U.rankedDiag_scales A)).symm.trans
    (iso.observe_eq (U.rankedDiag A))⟩

theorem realize_of_pair (p : Tableau U C A)
    [LengthComplete A] [AllLengths A] [Countable C] (rich : BatteryRich A)
    (mass : ∀ X i j, len A ((p.top X).rep i) = len A ((p.top X).rep j))
    {J : Type} {V : UFrame J} (r : V.Reindex (U.prod U))
    (h : BatteryIso ((p.reindex (U.prodFst U)).reindex r).top
      ((p.reindex (U.prodSnd U)).reindex r).top) :
    ∃ F : AF C A, own F = observe p.top (U.rankedDiag A) := by
  suffices g : ∀ s, ∀ ε > 0, ∀ᶠ i in U.f, ∀ᶠ j in U.f,
      (p.val i).Near (p.val j) s ε by
    obtain ⟨Q,c⟩ := Panel.complete rich p.val g
    exact p.realize Q c
  intro s ε hp
  let P (i : I × I) := (p.val i.1).Near (p.val i.2) s ε
  have e : ∀ᶠ j in V.f, P (r j) :=
    ((p.reindex (U.prodFst U)).reindex r).near ((p.reindex (U.prodSnd U)).reindex r)
      rich (fun X j => mass X (r j).1 (r j).2) h s hp
  exact (U.eventually_prod).mp (r.eventually_iff.mp e)

end OAI.NumberTheory.Langlands.Law.Tableau

