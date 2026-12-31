module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.RunProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ChartProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Lintel.Nozzle
public import OAI.NumberTheory.Langlands.AG.Well.Centered
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside
public import OAI.NumberTheory.Langlands.AG.QPFlat
import OAI.AlgebraicGeometry.Langlands.Morphisms
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Centered pocket normalization -/

@[expose] public noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lintel

open Wall AG Space

lemma here_naturality {k : Type} [Field k] {X Y : Space k} (f : X ⟶ Y) (x) :
    here x ≫ f = here (f.app x) :=
  hom_ext fun _ _ => f.naturality _ _

lemma earth_app (G : Ground) (ι) {A} (y : pt G.k A) :
    (earth G ι).app y = fun _ => 0 :=
  funext fun _ => map_zero (core.map G.p (fromBase A)).hom

variable {R : Roster}

namespace Water

open Langlands

abbrev River (R : Roster) (ι : Type) := R.line ×ₛ R.meadow ι
abbrev field (ι : Type) := Unit ⊕ ι
abbrev chart (R : Roster) (ι : Type) : River R ι ⟶ R.meadow (field ι) :=
  R.heading (𝟙 _)
abbrev raster (R : Roster) (ι) := chart R ι ≫ R.meadowFlat _
abbrev origin (R : Roster) (ι) := prod.lift R.origin (earth R.toGround ι)

def slot {ι : Type} : Option ι ≃ field ι :=
  ⟨fun | none => .inl () | some i => .inr i,
    Sum.elim (fun _ => none) some, by rintro (_|_) <;> rfl, by rintro (_|_) <;> rfl⟩

abbrev cord₀ (R : Roster) {ι : Type} (i : Option ι) :=
  AffSpace.coord (pt R.k) (slot i)
abbrev cord (R : Roster) {ι : Type} (i : Option ι) : (QC.unit (River R ι)).Sec :=
  (cord₀ R i).pull (raster R ι)

lemma cord_eval {ι} {A} (x : River R ι A) (i) :
    (cord R i).eval x = core.proj _ _ ((chart R ι).app x (slot i)) := by
  change ((R.meadowFlat _).app _).2 _ = _
  rw [Ground.meadowFlat_app]

lemma meadow_flat_perf (R : Roster) (ι) : PerfectEquiv R.p (R.meadowFlat ι) :=
  .comp (.of_isIso _ (R.meadowPerf ι)) (.proj _ _)

variable (R) [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [FlatAPI R.k] [R.Basis] (ι : Type) [Fintype ι]

abbrev tape (ι : Type) [Fintype ι] : List (Option ι) := Finset.univ.toList

lemma river_centered [CycleAPI R.k] [TotalChowAPI R.k] :
    Well.Centered (R.stream ι) (cord R) (tape ι) (origin R ι) := by
  let o := origin R ι ≫ chart R ι
  let f := R.meadowFlat (field ι)
  have C : Well.Centered (flatOp (toPt _)) (cord₀ R) (tape ι) (o ≫ f) := by
    apply Well.Centered.of_coords
    · exact ⟨Finset.nodup_toList _, fun _ _ _ h => Prod.ext rfl
        (funext (slot.surjective.forall.mpr (fun i => h i (by simp [tape])))),
        fun y w => ⟨(y, w ∘ slot.symm), rfl, fun i _ => congrArg w (slot.symm_apply_apply i)⟩⟩
    · intro A i _
      change (cord R i).eval ((origin R ι).app (A := A) ()) = 0
      rw [cord_eval]
      cases i with
      | none => exact map_zero (core.proj _ A).hom
      | some i =>
        change core.proj _ A ((earth _ _).app _ i) = 0
        erw [earth_app]
        exact map_zero (core.proj _ A).hom
  have m : Well.Centered (R.meadowOp _) (fun i => (cord₀ R i).pull f) (tape ι) o := by
    rw [Ground.meadowOp_eq]
    exact C.equiv _ (meadow_flat_perf R _).isHomeomorph.injective rfl
  rw [Ground.stream, R.meadow_chart_id, R.river_heading (.of_isIso _)]
  have op : OpenImm (chart R ι) := R.heading_open (.of_isIso _)
  have := op.mono
  exact m.flat op.bsmooth.flat (.of_vert_isIso_mono ⟨rfl⟩)

variable [ChartDimAPI R.k] [MeadowQP R.toGround] [QPFlatAPI R.k]

lemma meadow_dim : DimLE (R.meadow ι) (Fintype.card ι) := by
  have b := (Ground.Basis.ordinary (G := R.toGround) ι).flat
  have p := ((QPFlatAPI.flat_pt _ _).mp b).2
  have := (MeadowQP.pqp (G := R.toGround) ι).charted.quasiSober
  exact (p.of_homeo (meadow_flat_perf R ι).isHomeomorph.homeomorph.symm).dim_le

lemma river_dim : DimLE (River R ι) (Fintype.card ι + 1) := by
  have h := meadow_dim R (field ι)
  have e : (Fintype.card (field ι) : ℤ) = Fintype.card ι + 1 := by
    simp [field, add_comm]
  rw [← e]
  have op : OpenImm (chart R ι) := R.heading_open (.of_isIso _)
  exact (streamQP _).charted.dimLE_etale (MeadowQP.pqp _).charted op.etale h

lemma river_gen (x : (River R ι).Pt) (hx : HasDim x (Fintype.card ι + 1)) :
    ptMap prod.fst x ∈ R.generic := by
  let f : R.meadow ι ⟶ River R ι :=
    prod.lift (toPt _ ≫ R.origin) (𝟙 _)
  have s : IsPullback f (toPt _) prod.fst R.origin :=
    isPullback_of_app rfl (fun {_ _ _} h _ => congrArg Prod.snd h)
      fun _ x _ e => ⟨x.2, Prod.ext e.symm rfl, rfl⟩
  intro h
  obtain ⟨y, rfl⟩ := (Set.ext_iff.mp s.range_ptMap x).mpr h
  have d := ((MeadowQP.pqp _).charted.dimCl_map_le (streamQP _).charted f y)
  have l := dim_le_iff.mp (meadow_dim R ι) y
  replace hx : dimCl (ptMap f y) = (Fintype.card ι + 1 : ℕ) :=
    (hasDim_natCast ..).mp (by push_cast; exact hx)
  have lt : dimCl y < ((Fintype.card ι + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt (WithBot.coe_le_coe.mp l) (by exact_mod_cast Nat.lt_succ_self _)
  exact lt.not_ge (hx ▸ d)

end Water

namespace Pocket
variable {S : Shape R} {O : Layer S} [NeZero O.level] {x : S.atlas O.level (baseAlg R.k)}
  {c : Comb x} (p : Pocket O c)
  {y : O.space (baseAlg R.k)}

abbrev cord (i : Option S.Rung) : (QC.unit p.T).Sec := (Water.cord R i).pull p.aim

lemma eval_cord {A} (z : p.T A) (i) :
    (p.cord i).eval z = hose c (p.localize.app (p.cut.app z)) i := by
  refine (Water.cord_eval (p.aim.app z) i).trans ?_
  cases i <;> rfl

abbrev pass := ptMap p.base ⁻¹' O.generic

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [R.Basis]
  [FlatAPI R.k] [ChartDimAPI R.k] [MeadowQP R.toGround]

abbrev source : Op (toPt p.T) :=
  (R.stream _).thenAs (flatOp p.aim) (Subsingleton.elim ..)

variable {p}

section
variable [QPFlatAPI R.k]

lemma Fit.dim (h : p.Fit y) : DimLE p.T (S.dim + 1) :=
  h.tChart.dimLE (streamQP _).charted (S.card_rung ▸ Water.river_dim R _)

lemma Fit.hit (h : p.Fit y) (x : p.T.Pt) (hx : HasDim x (S.dim + 1)) : x ∈ p.pass := by
  rw [← S.card_rung] at hx
  have a := (h.tChart.hasDim (streamQP _).charted x).mpr hx
  have e := Water.river_gen R _ _ a
  rw [← ptMap_comp] at e
  change ptMap (p.cut ≫ (p.localize ≫ c.inc) ≫ prod.fst) _ ∈ _ at e
  rw [h.localizes] at e
  rw [pass, Layer.generic, Set.mem_preimage, Set.mem_preimage, ← ptMap_comp]
  exact e

end
variable [ChartChow R.k] [Slick R.k]

lemma Fit.water_centered [CycleAPI R.k] [TotalChowAPI R.k] (h : p.Fit y) :
    Well.Centered p.source p.cord (Water.tape S.Rung) (here p.site) :=
  (Water.river_centered R _).flat
    (Slick.et_bsmooth h.tChart.domain (streamQP _) h.tChart.etale).flat h.unique.flip

lemma Fit.source_strong (h : p.Fit y) : p.source.Strong (-(S.dim + 1)) := by
  have : MeadowLaw R.toGround := ⟨R.meadow_strong⟩
  rw [show -(S.dim + 1 : ℤ) = -1 + -(Fintype.card S.Rung : ℤ) + 0 by
    rw [S.card_rung]; omega]
  exact (R.stream_strong _).thenAs
    (Slick.et_bsmooth h.tChart.domain (streamQP _) h.tChart.etale).strong _

lemma Fit.grade_water [Good (pt R.k)] [ChowPointAPI R.k] (h : p.Fit y) :
    p.water ∈ grade p.T (S.dim + 1) := by
  change p.source.eval (ptClass R.k) ∈ grade p.T (S.dim + 1)
  simpa using
    h.source_strong.degree.eval (pt_duality R.k).degree

end Pocket
end OAI.NumberTheory.Langlands.LatticeModifications.Lintel
