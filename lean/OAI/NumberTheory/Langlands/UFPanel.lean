module

public import OAI.NumberTheory.Langlands.BUP.Assemble
public import OAI.NumberTheory.Langlands.Probe.Shape
public import OAI.NumberTheory.Langlands.BUP.Map
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
public import OAI.NumberTheory.Langlands.TriCat.Stable
public import OAI.NumberTheory.Langlands.Price.CompareDefs
import OAI.NumberTheory.Langlands.Moves
import OAI.NumberTheory.Langlands.BUP.SendD
import OAI.NumberTheory.Langlands.DSeries.DSeriesBasic
import OAI.NumberTheory.Langlands.TriCat.StableOrth
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.DG.Induct

/-!
# Bounded ultraproduct of probes

This is at the level of families of ordinary coefficients, not delayed
approximants (for most of this file this distinction does not matter).

`K.panel`: bounded ultraproduct, Bulk and Neg tested at every line.
`K.project`: arrow to probe over ultraproduct coefficients, just sendD.
`m.spool`: assemble a probe from any pointwise Bulk family.

See `Matches.projects`, `Projects.iso` (even when source and target are
different bounded-ultraproduct shapes).

-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.BUP

open _root_.CategoryTheory Limits DG Filter Probe
open scoped ZeroObject

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}}
  {ι : Type} (K : BUP U C) (G : Type) [AddCommGroup G] [LinearOrder G]
  [IsOrderedAddMonoid G] (d : ι → ℕ)

/-- UF of probes. -/
def panel : BUP U (fun i => Probe.cat G d (C i)) where
  Bulk X := ∀ x, K.Bulk (fun i => (X i).ob (corner d x))
  Neg X := ∀ x, K.Neg (fun i => (X i).ob (corner d x))
  priced := K.priced

variable [∀ i, Stable (C i)]

/-- Arrow to probe of UF. Also defined on any other BUP shape on probes. -/
abbrev project (L : BUP U (fun i => Probe.cat G d (C i))) :
    L.cat ⟶ Probe.cat G d K.cat :=
  L.sendD K (shape G d) id (fun _ => 𝟙 _)


variable {K G d}
variable {s : Series U C}
variable {X : ∀ i, (Probe.cat G d (C i)).Obj}

lemma corner_gen {S : (shape G d).Obj → Prop}
    (h : (cpx (Line G d)).triCat.Stable S) (corners : ∀ x, S (corner d x))
    (w : (shape G d).Obj) : S w :=
  tw.induction S (fun _ => h.via_zero) (fun g => h.right ⟨_,_,g⟩) w
    (fun _ => ((tw.shift _ _).stable_iff h).mpr (corners _))

section
variable (s) {T : TriCat} {F : ∀ i, T ⥤ (C i).triCat} (e : ∀ i, TriCat.Exact (F i))
include e

lemma stable_bulk_series : T.Stable (fun x => s.Bulk (fun i => (F i).obj x)) :=
  .of_susp (s.bulk_isZero (Eventually.of_forall fun i => (e i).isZero (isZero_zero _)))
    (fun t => s.bulk_susp_iff (Eventually.of_forall fun i => t.map (e i)))
    (fun t => s.bulk_ext (Eventually.of_forall fun i => t.map (e i)))

lemma stable_neg_series : T.Stable (fun x => s.Neg (fun i => (F i).obj x)) :=
  .of_susp (s.neg_isZero (Eventually.of_forall fun i => (e i).isZero (isZero_zero _)))
    (fun t => s.neg_susp_iff (Eventually.of_forall fun i => t.map (e i)))
    (fun t => s.neg_ext (Eventually.of_forall fun i => t.map (e i)))
end


namespace Matches

variable (m : K.Matches s)

include m

lemma panel_bulk_at (b : (K.panel G d).Bulk X) (w) : K.Bulk (fun i => (X i).ob w) :=
  m.bulk.mpr <|
    corner_gen (stable_bulk_series s (fun i => ((spec G d).under (X i)).exact))
      (fun x => m.bulk.mp (b x)) w

lemma panel_neg_at (b : (K.panel G d).Bulk X) (n : (K.panel G d).Neg X) (w) :
    K.Neg (fun i => (X i).ob w) :=
  (m.neg (m.panel_bulk_at b w)).mpr <|
    corner_gen (stable_neg_series s (fun i => ((spec G d).under (X i)).exact))
      (fun x => (m.neg (b x)).mp (n x)) w

/-- Ascend from a pointwise bulk family independently of panel validity. -/
abbrev spool (X : ∀ i, (Probe.cat G d (C i)).Obj) (b : (K.panel G d).Bulk X) :
    (Probe.cat G d K.cat).Obj :=
  K.q.comp (K.assemble X (m.panel_bulk_at b))

lemma spool_corner (b : (K.panel G d).Bulk X) (x) :
    (m.spool X b).ob (corner d x) = K.ob ⟨_, b x⟩ := rfl

end Matches

variable {L : BUP U (fun i => Probe.cat G d (C i))}

/-- Specification of the projection. -/
abbrev Projects (L : BUP U (fun i => Probe.cat G d (C i))) (K : BUP U C) : Prop :=
  L.ViaD K (shape G d) id (fun _ => 𝟙 _) (K.project G d L)

lemma Matches.projects [Law] [U.CI] (m : K.Matches s) (v : L.Valid)
    (b : ∀ x, L.Bulk x → (K.panel G d).Bulk x)
    (n : ∀ x, L.Bulk x → L.Neg x → (K.panel G d).Neg x) :
    L.Projects K := by
  unfold Projects ViaD project sendD
  simp only [id_eq, Category.comp_id]
  exact v.flowD_enh m.valid (fun i => (L.eval i).enh)
    (fun x => m.panel_bulk_at (b _ x.2))
    (fun x nx => m.panel_neg_at (b _ x.2) (n _ x.2 nx))

lemma Projects.iso (p : L.Projects K) (m : K.Matches s) (x : L.pre.Obj)
    (b : (K.panel G d).Bulk x.1) :
    Nonempty ((K.project G d L).obj (L.ob x) ≅ m.spool x.1 b) := by
  apply ViaD.obj p x (K.assemble x.1 (m.panel_bulk_at b))
  intro i
  rw [K.assemble_proj]
  exact ⟨DMap.objId ..⟩


end OAI.NumberTheory.Langlands.BUP

namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory Filter DG BUP

variable {I J : Type}
variable {C A : I → TriCat.{0}}

/-- Uniform control over a family of price systems, by all their corners.
Only needs basic finite phase bounds here. Can restrict corner recovery
to a specified subset, by temporarily restricting J itself. -/
structure Till (V : ∀ i, Price (C i)) (P : ∀ i, Price (A i))
    (Γ : ∀ i, J → C i ⥤ A i) : Prop where
  exact : ∀ i x, TriCat.Exact (Γ i x)
  sends : ∀ x, ∃ δ, ∀ i, (V i).Sends (P i) (Γ i x) δ
  eval_mass : ∀ x, ∃ c : ℝ, 0 < c ∧ ∀ i X, (P i).mass ((Γ i x).obj X) ≤ c * (V i).mass X
  recover_band : ∃ (s : Finset J) (δ : ℝ), ∀ i X a b,
    (∀ x ∈ s, (P i).Ioc a b ((Γ i x).obj X)) → (V i).Ioc (a - δ) (b + δ) X
  recover_mass : ∃ (s : Finset J) (c : ℝ), 0 < c ∧ ∀ i X (ε : ℝ), 0 ≤ ε →
    (∀ x ∈ s, (P i).mass ((Γ i x).obj X) ≤ ε) → (V i).mass X ≤ c * ε

namespace Till

variable {V : ∀ i, Price (C i)} {P : ∀ i, Price (A i)} {Γ : ∀ i, J → C i ⥤ A i}
  (h : Till V P Γ)
  {X : ∀ i, C i}


open Topology

lemma recover_sum (h : Till V P Γ) :
    ∃ (s : Finset J) (c : ℝ), 0 < c ∧ ∀ i X,
      (V i).mass X ≤ c * ∑ x ∈ s, (P i).mass ((Γ i x).obj X) := by
  obtain ⟨s,c,p,f⟩ := h.recover_mass
  refine ⟨s,c,p,fun i X => f i X _ ?_ (fun x hx => ?_)⟩
  · exact Finset.sum_nonneg fun _ _ => (P i).mass_nonneg _
  · exact Finset.single_le_sum (f := fun x => (P i).mass ((Γ i x).obj X))
      (fun _ _ => (P i).mass_nonneg _) hx

private lemma moves (h : Till V P Γ) (U : UFrame I) (x) :
    ∃ δ k, (DSeries.now U C V).Moves (DSeries.now U A P) (fun i => Γ i x) δ k := by
  obtain ⟨_, f⟩ := h.sends x
  obtain ⟨_, _, g⟩ := h.eval_mass x
  exact ⟨_, _, Eventually.of_forall fun i =>
    Price.moves_delay (h.exact _ _) (f i) (g i)⟩

lemma neg_iff (h : Till V P Γ) (U : UFrame I) :
    (DSeries.now U C V).Neg X ↔
      ∀ x, (DSeries.now U A P).Neg (fun i => (Γ i x).obj (X i)) := by
  constructor
  · intro t x
    obtain ⟨_, _, a⟩ := h.moves U x
    exact a.neg t
  intro t
  obtain ⟨s,c,-,f⟩ := h.recover_sum
  change ∀ x, Tendsto (fun i => (P i).mass ((Γ i x).obj (X i))) U.f (𝓝 0) at t


  refine squeeze_zero (fun i => (V i).mass_nonneg _) (fun i => f i (X i)) ?_
  simpa using (tendsto_finsetSum s (fun x _ => t x)).const_mul c

lemma bulk_iff (h : Till V P Γ) (U : UFrame I) :
    (DSeries.now U C V).Bulk X ↔
      ∀ x, (DSeries.now U A P).Bulk (fun i => (Γ i x).obj (X i)) := by
  constructor
  · intro t x
    obtain ⟨_, _, a⟩ := h.moves U x
    exact a.bulk t
  intro t
  constructor
  · obtain ⟨s,δ,f⟩ := h.recover_band
    choose a b ha using fun x => (t x).band
    obtain ⟨l,hl⟩ := (s.finite_toSet.image a).bddBelow
    obtain ⟨r,hr⟩ := (s.finite_toSet.image b).bddAbove
    refine ⟨l - δ, r + δ, ((eventually_all_finset s).mpr (fun x _ => ha x)).mono ?_⟩
    intro i hi
    exact f i (X i) l r (fun x hx => (hi x hx).mono (hl ⟨_,hx,rfl⟩) (hr ⟨_,hx,rfl⟩))
  · obtain ⟨s,c,-,f⟩ := h.recover_sum
    obtain ⟨k,hk⟩ := ((tendsto_finsetSum s fun x _ =>
      (t x).tendsto_mass).const_mul c).isBoundedUnder_le
    exact ⟨k, Eventually.mono hk fun i hi => (f i (X i)).trans hi⟩

end Till


end OAI.NumberTheory.Langlands.Probe

namespace OAI.NumberTheory.Langlands.BUP

open DG Probe _root_.CategoryTheory

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {ι : Type} {K : BUP U C} {G : Type} [AddCommGroup G] [LinearOrder G]
  [IsOrderedAddMonoid G] {d : ι → ℕ}
  {P : Prices C}
  {V : Prices (fun i => Probe.cat G d (C i))}

lemma MatchesNow.of_till (m : K.MatchesNow P) (h : Till V P (fun i => Probe.eval G d (C i))) :
    (K.panel G d).MatchesNow V where
  priced := m.priced
  bulk {_} := by
    rw [series, h.bulk_iff]
    exact forall_congr' fun _ => m.bulk (X := _)
  neg {_} b := by
    rw [series, h.neg_iff]
    exact forall_congr' fun x => m.neg (b x)

end OAI.NumberTheory.Langlands.BUP
