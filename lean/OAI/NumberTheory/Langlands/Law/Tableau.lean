module

public import OAI.NumberTheory.Langlands.Law.Panel
public import OAI.NumberTheory.Langlands.Law.Step
public import OAI.NumberTheory.Langlands.Law.Amp
import OAI.NumberTheory.Langlands.UFrame.BatteryLift

/-! Raw representatives of diagrams; stable isomorphism lifting. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac Topology
open Filter

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
  {C A : Ac.{0}} [Abel A] [Measured A]

local notation "R" => U.ranked fun _ => A
local notation "B" => Step U A

/-- Diagram in step with strict lifts of all arrows. -/
structure Tableau (U : UFrame I) (C A : Ac.{0}) [Abel A] [Measured A] where
  top : AF C (Step U A)
  arr : ∀ {X Y}, Mor X Y → ∀ i, Mor ((top X).rep i) ((top Y).rep i)
  eq : ∀ {X Y} (f : Mor X Y), (U.ranked _).map _ _ (arr f) = top.map f

namespace Tableau

variable (p q : Tableau U C A)

@[instance_reducible] def val (i : I) : Panel C A := ⟨_,fun f => p.arr f i⟩

@[instance_reducible] def diag (U : UFrame I) (F : AF C A) : Tableau U C A :=
  ⟨F.seq (U.rankedDiag A), fun f _ => F.map f, fun _ => (U.rankedDiag_map _ _).symm⟩

@[instance_reducible] def reindex {J : Type} {V : UFrame J} (r : V.Reindex U) :
    Tableau V C A where
  top := p.top.seq (r.ranked _)
  arr f j := p.arr f (r j)
  eq f := by rw [AF.seq_map, ← p.eq, r.ranked_map]; rfl

variable [Tensor A] [TensorMeasured A]

@[instance_reducible] def amp (W : B) : Tableau U C A where
  top := Law.amp p.top W
  arr f i := p.arr f i ▷ₐ W.rep i
  eq {X Y} f := by
    have h := UFrame.ranked_map_wr (p.top X) (p.top Y) W (p.arr f)
    rw [p.eq] at h; exact h

omit [Tensor A] [TensorMeasured A] in
theorem close (e : AI p.top q.top)
    (d : ∀ X i, IsoA ((p.top X).rep i) ((q.top X).rep i))
    (h : ∀ X, (R).map _ _ (fun i => (d X i).hom) = (e.app X).hom)
    (s) {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ i in U.f, (p.val i).Close (q.val i) s ε := by
  let ok i (a : Panel.Arr C) :=
    dist (p.arr a.2.2 i ≫ₐ (d _ i).hom) ((d _ i).hom ≫ₐ q.arr a.2.2 i) ≤ ε
  have any (a) : ∀ᶠ i in U.f, ok i a := by
    obtain ⟨X,Y,f⟩ := a
    have t := (U.ranked_transfers _).rk (p.top X) (q.top Y)
      (fun i => p.arr f i ≫ₐ (d Y i).hom - (d X i).hom ≫ₐ q.arr f i)
    rw [(R).map_sub,(R).map_seq,(R).map_seq,p.eq,q.eq,h,h,e.natural,
      sub_self,Length.rk_zero] at t
    exact t.eventually (ge_mem_nhds hp)
  filter_upwards [(eventually_all_finset s).mpr (fun a _ => any a)] with i hi
  exact ⟨fun X => d X i,fun f hf => hi _ hf⟩


theorem near [Countable C] [AllLengths A] (rich : BatteryRich A)
    (eq : ∀ X i, len A ((p.top X).rep i) = len A ((q.top X).rep i))
    (h : BatteryIso p.top q.top)
    (s) {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ i in U.f, (p.val i).Near (q.val i) s ε := by
  obtain ⟨Z,z,h⟩ := h
  obtain ⟨W,w,f⟩ := UFrame.exists_cell_battery z
  obtain ⟨e⟩ := h.fits f
  obtain ⟨V,M,v,m,g⟩ := UFrame.battery_iso (fun _ => rich) e.app
    (fun X i => show len A ((p.top X).rep i ⊗ₒ W.rep i) =
      len A ((q.top X).rep i ⊗ₒ W.rep i) by rw [len_tObj,len_tObj,eq])
  choose d k using g
  filter_upwards [(((p.amp W).amp V).amp M).close (((q.amp W).amp V).amp M)
    ((e.post _).post _) d k s hp] with i hi
  change Panel.Close ((((p.val i).amp (W.rep i)).amp (V.rep i)).amp (M.rep i))
    ((((q.val i).amp (W.rep i)).amp (V.rep i)).amp (M.rep i)) s ε at hi
  exact hi.merge.merge.of_battery rich
    (by rw [len_tObj,len_tObj,v i,m i,w i,mul_one,mul_one])

end Tableau
end OAI.NumberTheory.Langlands.Law

