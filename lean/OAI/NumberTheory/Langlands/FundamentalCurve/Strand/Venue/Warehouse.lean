module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Visits
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Fare

/-! The realized ideal of a profile. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L} {S : Arith} {ι : Map L.H S}

open Filter Topology

variable {p q : L.Pt → ℝ}
    {f : ℕ → Gauge L.H}
    {g : ℕ → Gauge S}

def Ships (ι : Map L.H S) (f : ℕ → Gauge L.H) (g : ℕ → Gauge S) :=
  ∀ n, Gauge.Sent ι.c (f n) (g n)

lemma ships (t : Gauge.TakenSeq ι.c f g) : Ships ι f g :=
  fun n => (Gauge.unitFare ι).sent (t n)

lemma Correspondence.ships_equivalent (P : D.Correspondence)
    {f' g'}
    (h : D.Represents f p) (k : D.Represents f' p)
    (s : Ships ι f g) (t : Ships ι f' g') :
    Gauge.Equivalent g g' :=
  Tendsto.congr (fun n => by rw [(Gauge.unitFare ι).delta (s n) (t n),one_mul])
    ((P.equivalent h k).mpr .rfl)

lemma Correspondence.receipt (ι : Map L.H S) (P : D.Correspondence) (a : InCone (eta L) p) :
    ∃ f g, D.Represents f p ∧ Gauge.TakenSeq ι.c f g := by
  obtain ⟨f,h⟩ := P.seq a
  choose g t using fun n => (Gauge.unitFare ι).takes (f n)
  exact ⟨f,g,h,t⟩

structure Warehouse (D : Venue L) (ι : Map L.H S) : Prop extends D.Bills, D.Correspondence where
  tends {p : L.Pt → ℝ} : InCone (eta L) p → D.Tends ι p (D.ideal ι p)

lemma Correspondence.warehouse [Gauge.CompleteReplica S]
    (P : D.Correspondence) (F : D.Bills) : D.Warehouse ι where
  toCorrespondence := P
  toBills := F
  tends a := by
    obtain ⟨f,g,h,t⟩ := P.receipt ι a
    obtain ⟨I,l⟩ := Gauge.CompleteReplica.complete
      ((Gauge.unitFare ι).effective h.1 (ships t))
    exact D.ideal_spec ι ⟨I, fun _ _ h' t' =>
      (P.ships_equivalent h' h (ships t') (ships t)).trans l⟩

namespace Warehouse

variable (P : D.Warehouse ι)
include P

lemma limit (a : InCone (eta L) p) (I) : D.Tends ι p I ↔ D.ideal ι p = I := by
  obtain ⟨f,g,h,t⟩ := P.receipt ι a
  exact ⟨fun k => Gauge.Lands.unique (P.tends a h t) (k h t), fun e => e ▸ P.tends a⟩

lemma lands (h : D.Represents f p) (s : Ships ι f g) :
    Gauge.Lands g (D.ideal ι p) := by
  obtain ⟨_,_,k,t⟩ := P.receipt ι h.2.1
  exact (P.ships_equivalent h k s (ships t)).trans (P.tends h.2.1 k t)

lemma ideal_mul (a : InCone (eta L) p) (b : InCone (eta L) q) :
    D.ideal ι (p + q) = D.ideal ι p * D.ideal ι q := by
  obtain ⟨f,g,h,t⟩ := P.receipt ι a
  obtain ⟨f',g',h',t'⟩ := P.receipt ι b
  exact Gauge.Lands.unique (P.lands (P.add h h')
    (ships (fun n => Gauge.Taken.product ι.toTMap (t n) (t' n))))
    ((P.lands h (ships t)).product (P.lands h' (ships t')))

lemma mass (a : InCone (eta L) p) :
    (D.ideal ι p).mass = ∫ x, p x ∂eta L := by
  obtain ⟨f,g,h,t⟩ := P.receipt ι a
  refine tendsto_nhds_unique (P.lands h (ships t)).mass ((P.mass_lim h).congr fun n => ?_)
  rw [(Gauge.unitFare ι).mass (ships t n),one_mul]

lemma law : IdealLaw (eta L) (D.ideal ι) :=
  ⟨P.ideal_mul,P.mass⟩

end Warehouse
end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
