module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.Move

/-! # Support on the special fiber -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
open AG Space _root_.CategoryTheory Farm Collapse Lab

variable {R : Roster} {S : Shape R} {σ : Type}

abbrev X (Q : Counter S σ) := Q.M.special.space
abbrev gd (Q : Counter S σ) := Q.M.special.gd

def extent (Q : Counter S σ) (d : Q.E) : Set Q.X.Pt :=
  ptMap Q.M.spIncl ⁻¹' Q.costs.supp d

variable {Q : Counter S σ}

lemma Healthy.dom (h : Q.Healthy) (s : Q.M.Sees) {d e : Q.E} :
    Dom d e ↔ Q.extent d ⊆ Q.extent e := by
  rw [Q.costs.dom h.good.toRegular h.rows.some]
  refine ⟨Set.preimage_mono,?_⟩
  intro a p r
  obtain ⟨p,rfl⟩ := s (Q.costs.eff d) r
  exact a (a:=p) r

lemma apart_iff [Finite σ] (s : Q.M.Sees) {d e : Q.E} :
    Q.desk.apart d e ↔ Disjoint (Q.extent d) (Q.extent e) := by
  change Disjoint _ _ ↔ _
  refine ⟨fun h => h.preimage _,?_⟩
  intro h
  apply Set.disjoint_left.mpr
  intro p a b
  obtain ⟨p,rfl⟩ := s (Q.costs.eff d) a
  exact Set.disjoint_left.mp h (show p ∈ _ from a) b

lemma Healthy.extent_add (h : Q.Healthy) (d e : Q.E) :
    Q.extent (d+e) = Q.extent d ∪ Q.extent e := by
  rw [extent,Q.costs.supp_add h.good.toRegular]; rfl

lemma Healthy.extent_zero (h : Q.Healthy) :
    Q.extent 0 = ∅ := by rw [extent,Q.costs.supp_zero h.good.toRegular]; rfl


lemma Healthy.extent_top [Finite σ] (h : Q.Healthy) :
    Q.extent Q.desk.top = Set.univ := by
  change Q.extent Q.costs.scalar = _
  rw [extent,Q.costs.supp_scalar h.good.toRegular]
  apply Set.eq_univ_iff_forall.mpr
  intro p
  induction p with
  | point A x p =>
    rw [Set.mem_preimage,ptMap_point]
    exact QC.Sec.mem_zeroSet _ (Q.M.param_sp x) _

namespace Battalion

variable {B : Battalion S σ} {i j k : B.I}

abbrev Region (i : B.I) := Set (B.q i).X.Pt

namespace Move

def region (f : B.Move i j) (s : Region i) : Region j :=
  ptMap f.ref.sp ⁻¹' s

lemma region_mono (f : B.Move i j) : Monotone f.region := fun _ _ h => Set.preimage_mono h

@[simp] lemma region_empty (f : B.Move i j) : f.region ∅ = ∅ := rfl
@[simp] lemma region_univ (f : B.Move i j) : f.region Set.univ = Set.univ := rfl

@[simp] lemma region_union (f : B.Move i j) (s t) :
    f.region (s ∪ t) = f.region s ∪ f.region t := rfl

@[simp] lemma region_inter (f : B.Move i j) (s t) :
    f.region (s ∩ t) = f.region s ∩ f.region t := rfl

variable [B.Rich]

@[simp] lemma id_region (s : Region i) : (id i).region s = s := by
  ext; simp [id,region]

lemma comp_region (g : B.Move j k) (f : B.Move i j) (s) :
    (g.comp f).region s = g.region (f.region s) := by
  ext; simp [comp,region,ptMap_comp]

variable [Finite σ]

lemma eCost_depth (f : B.Move i j) (d) :
    (B.q j).costs.eCost (f.depth d) = f.ref.fee ((B.q i).costs.eCost d) :=
  f.good.eCost_depth (B.healthy j) _

@[simp] lemma extent_depth (f : B.Move i j) (d) :
    (B.q j).extent (f.depth d) = f.region ((B.q i).extent d) := by
  change (B.q j).M.supp _ = _
  rw [eCost_depth]
  exact f.nice.supp ((B.q i).costs.eff d)

end Move

variable [B.Rich]

lemma dom {d e : (B.q i).E} : Dom d e ↔ (B.q i).extent d ⊆ (B.q i).extent e :=
  (B.healthy i).dom (B.sees i)

lemma dom_add {c d e : (B.q i).E}
    (h : (B.q i).extent c ⊆ (B.q i).extent d ∪ (B.q i).extent e) :
    Dom c (d + e) := by rwa [dom,(B.healthy i).extent_add]

end Battalion
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
