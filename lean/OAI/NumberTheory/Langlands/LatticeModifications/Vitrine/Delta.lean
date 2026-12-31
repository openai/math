module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vitrine.Core
public import OAI.NumberTheory.Langlands.AG.Chern
public import OAI.NumberTheory.Langlands.LatticeModifications.RelPic

import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.RelPicGauge
import OAI.NumberTheory.Langlands.LatticeModifications.Panel
import OAI.NumberTheory.Langlands.AG.QC.DualIso
import OAI.NumberTheory.Langlands.AG.SpaceBase
import OAI.NumberTheory.Langlands.HasRankExact

/-!
# The Delta calculation for the discrepancy example

On the new chain C₀ ≤ M ≥ C₂, take the section
    C₀ / pM ⟶ M / C₂.
Relative determinants express its Chern class as twice that of the
y comparison bottle, modulo classes pulled from the old chain.
Hence the two classes (that Chern class, and twice the bottle class)
agree after testing over a point of that chain.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vitrine
open AG Space GhostSystem.Lat

section Fees

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k]
variable {X Y : Space k} {G : GD X}

private def charge₁ : EPic G →+ A X :=
  AddMonoidHom.mk' (EPic.lift (fun L => c1 L.val) (fun _ _ e =>
    c1_iso ((EQC.forget G).mapIso e))) fun a b => by
      induction a; induction b
      rename_i L M
      exact c1_mul L.val M.val

private def charge : (ℚ ⊗[ℤ] EPic G) →ₗ[ℚ] A X :=
  LinearMap.liftBaseChange ℚ charge₁.toIntLinearMap

private lemma charge_cls (r : ℚ) (L : ELine G) :
    charge (r ⊗ₜ[ℤ] L.cls) = r • c1 L.val := by
  rw [charge, LinearMap.liftBaseChange_tmul]; rfl

private lemma pull_charge {f : Y ⟶ X} {H : GD Y} (u : H.Map G f) (z : ℚ ⊗[ℤ] EPic G) :
    A.pull f (charge z) = charge (EPic.pullQ u z) := by
  induction z with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | tmul r a =>
    induction a with
    | cls L =>
      rw [EPic.pullQ_tmul, EPic.pull_cls, charge_cls, charge_cls]
      exact (map_smul ..).trans (congrArg (r • ·) (c1_pull L.val f).symm)

set_option backward.isDefEq.respectTransparency.types false in
private lemma c1_pt (L : QC.Line (pt k)) : c1 L = 0 := by
  have : c1 (QC.Line.one (pt k)) = 0 :=
    map_zero (charge₁ (G := GD.discrete (pt k)))
  rw [← this]
  let : IsLocalRing (baseAlg k) := inferInstanceAs (IsLocalRing k)
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L (show pt k (baseAlg k) from ⟨⟩)
  refine c1_iso (QC.isoOfEquiv (fun x => (e.map (y := x) (fromBase _) rfl).coeffL) ?_)
  intro A B x y φ h m
  have q := (e.map (y := x) (fromBase _) rfl).coeff_map φ h m
  simp only [QC.Line.Frame.map_map, fromBase_comp] at q
  exact q

private lemma annuls (pt0 : pt k ⟶ X) (z : ℚ ⊗[ℤ] EPic G) :
    A.pull pt0 (charge z) = 0 := by
  induction z with
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | tmul r a =>
    induction a
    rw [charge_cls, map_smul, ← c1_pull, c1_pt, smul_zero]

variable {p : ℕ} [Fact p.Prime] [ZeroCast k p]
variable {s : GhostSystem p G 2}

private abbrev fee (L M : s.Lat) := charge (L.relPic M)

variable [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr]
variable {L M L' M' : s.Lat}

private abbrev gap (h : Down 1 L M) : ELine G :=
  ⟨_, h.hasRank⟩

private abbrev between (h : Down 1 L M) (h' : Down 1 L' M') : QC.Line X :=
  ⟨_, QC.HasRank.homObj (E := (gap h).val.bund) h.hasRank h'.hasRank⟩

variable [RelPicAPI p k]

private lemma pull_fee [PerfectLocal p Y] {f : Y ⟶ X} {H : GD Y}
    [PerfectLocal p H.arr] (u : H.Map G f) (h : L.Near M) :
    A.pull f (fee L M) = fee (L.pull u) (M.pull u) := by
  rw [fee, pull_charge u, h.pull_relPic]

private lemma fee_gap (h : Down 1 L M) :
    fee L M = charge₁ (gap h).cls := by
  rw [fee, h.relPic, charge_cls, one_smul]
  exact c1_iso (L.quot _ h.le).val.exteriorOne

private lemma c1_between (h : Down 1 L M) (h' : Down 1 L' M') :
    c1 (between h h') = -fee L M + fee L' M' := by
  rw [fee_gap h, fee_gap h', ← map_neg, ← map_add,
    ← ELine.cls_dual, ← ELine.cls_mul]
  exact c1_iso (QC.dualTensorIso (gap h).val.bund (gap h').val.sheaf).symm

end Fees

variable {p : ℕ} [Fact p.Prime]

private lemma qp_ext {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {a b : QuotientPoint R M n} (h : a.kernel ≤ b.kernel) : a = b := by
  have inj := a.hasRank.injective_of_surjective b.hasRank (Submodule.factor_surjective h)
  refine QuotientPoint.ext (le_antisymm h fun v hv => (Submodule.Quotient.mk_eq_zero _).mp
    (inj ?_))
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr hv

private lemma down_ext {A : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]
    {a b m : Lat p 2 A} (h : Lat.Down 1 m a) (g : Lat.Down 1 m b)
    (i : a.sub ≤ b.sub) : a = b := by
  rw [← Lat.modify_point h, ← Lat.modify_point g]
  exact congrArg _ (qp_ext (spanMap_mono (Submodule.comap_mono i)))

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k]

section
variable [ZeroCast k p] [PerfectRing k p] [RelPicAPI p k]
variable {X : Space k} {G : GD X} [PerfectLocal p X] [PerfectLocal p G.arr]
    {s : GhostSystem p G 2}
    {M C D : s.Lat}

-- The section and class formula, on anyone's pair of modifications.
private lemma diagonal (h : Down 1 M C) (g : Down 1 M D) :
    ∃ L : QC.Line X,
      (∃ f : L.sheaf.Sec, ∀ {A : CommAlgCat k} [PerfectRing A p] (x : X A),
        f.eval x = 0 → C.atPt x = D.atPt x) ∧
      c1 L = fee M C + fee M C + fee (C.shrink 1) D := by
  have h' : Down 1 C (M.shrink 1) := fun _ _ x =>
    (Lat.down_reverse (by decide)).mpr (h x)
  let f := (cmp h'.le g.le h.le g.shrink_le).hom
  refine ⟨between h' g, ⟨QC.homNote _ f, ?_⟩, ?_⟩
  · intro A _ x e
    change f.appL x = 0 at e
    refine down_ext (h x) (g x) ?_
    intro v hv
    let w : (C.atPt x).sub := ⟨v,hv⟩
    have key := cmp_proj h'.le g.le h.le g.shrink_le x w
    exact (g.proj_eq_zero x _).mp (key.symm.trans (LinearMap.congr_fun e _))
  rw [c1_between h' g]
  unfold fee
  simp only [← map_add, ← map_neg]
  congr 1
  have u : (M.shrink 1).Near (C.shrink 1) :=
    h'.near.symm.trans (near_shrink ..)
  have v : (C.shrink 1).Near D :=
    (near_shrink _ C).symm.trans (h.near.symm.trans g.near)
  rw [h'.near.relPic_neg]
  calc
    _ = M.relPic C + (M.shrink 1).relPic D := by
      rw [← h.near.relPic_add (h.near.symm.trans g.near), add_left_comm,
        h'.near.symm.relPic_add (h.near.symm.trans g.near)]
    _ = _ := by rw [← u.relPic_add v, h.near.relPic_shrink, add_assoc]

end

-- Endpoints and middle of a chain
variable [CharP k p] [IsAlgClosed k] [RelPicAPI p k]
variable {X Y : Space k}

private def lattice (f : X ⟶ latSpace p k 2 Unit) := lat.family (f ≫ pi.π _ ())

omit [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k] [RelPicAPI p k] in
private lemma down_x (f : X ⟶ chain p k [x]) :
    Down 1 (lattice (f ≫ chain.src ..)) (lattice (f ≫ chain.tgt ..)) :=
  fun _ _ a => (chain.panel.edge (f.app a)).down rfl

omit [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k] [RelPicAPI p k] in
private lemma down_y (f : X ⟶ chain p k [y]) :
    Down 1 (lattice (f ≫ chain.tgt ..)) (lattice (f ≫ chain.src ..)) :=
  fun _ _ a => (chain.panel.edge (f.app a)).up rfl

-- Fee of the y-edge, and a corrective term depending only on endpoints.
private def gain (f : X ⟶ chain p k [y]) :=
  fee (lattice (f ≫ chain.tgt ..)) (lattice (f ≫ chain.src ..))

private def seam (a b : X ⟶ latSpace p k 2 Unit) :=
  fee ((lattice a).shrink 1) (lattice b)

private lemma pull_gain [PerfectLocal p X] [PerfectLocal p Y]
    (g : Y ⟶ X) (f : X ⟶ chain p k [y]) :
    A.pull g (gain f) = gain (g ≫ f) :=
  pull_fee (GD.fromDiscrete _ g) (down_y f).near

private lemma pull_seam [PerfectLocal p X] [PerfectLocal p Y]
    (g : Y ⟶ X) {a b : X ⟶ latSpace p k 2 Unit}
    (h : (lattice a).Near (lattice b)) :
    A.pull g (seam a b) = seam (g ≫ a) (g ≫ b) :=
  pull_fee (GD.fromDiscrete _ g) ((near_shrink _ _).symm.trans h)

open chain (left right src tgt)
open pair (fst snd)

variable (p k) in
private def newGain : A (chain p k [y,x]) := gain (left p k [y] [x])

variable (p k) in
private def oldGain : A (chain p k [x,y]) := gain (right p k [x] [y])

private lemma ink_cost :
    c1 (ink p k) = -A.pull (fst ..) (oldGain p k) +
      A.pull (snd ..) (newGain p k) := by
  symm
  refine (congrArg₂ (fun a b => -a + b)
    (pull_gain (fst p k [x,y] [y,x]) (right p k [x] [y]))
    (pull_gain (snd p k [x,y] [y,x]) (left p k [y] [x]))).trans ?_
  symm
  exact c1_between (pair.pen_down p k x y false) (pair.pen_down p k x y true)

private lemma seam_glue :
    A.pull (snd p k [x,y] [y,x]) (seam (src ..) (tgt ..)) =
      A.pull (fst p k [x,y] [y,x]) (seam (src ..) (tgt ..)) := by
  have n : (lattice (src p k [y,x])).Near (lattice (tgt ..)) :=
    (down_y (left p k [y] [x])).near.symm.trans (down_x (right p k [y] [x])).near
  have o : (lattice (src p k [x,y])).Near (lattice (tgt ..)) :=
    (down_x (left p k [x] [y])).near.trans (down_y (right p k [x] [y])).near.symm
  rw [pull_seam _ n, pull_seam _ o, pair.condition_src, pair.condition_tgt]

private lemma style :
    ∃ L, Returns p k L ∧
      c1 L = newGain p k + newGain p k + seam (src ..) (tgt ..) := by
  obtain ⟨L, ⟨s, hs⟩, c⟩ :=
    diagonal (down_y (left p k [y] [x])) (down_x (right p k [y] [x]))
  refine ⟨L, ⟨s, fun a h => ?_⟩, c⟩
  funext ⟨⟩
  have e : lat.lattice (a.src ()) = lat.lattice (a.tgt ()) := hs a h
  rw [← lat.pt_lattice (a.src ()), e, lat.pt_lattice]

variable (p k) in
/-- The Delta input for the discrepancy example. -/
public theorem delta : Delta p k := by
  obtain ⟨L, r, c⟩ := style (p := p) (k := k)
  refine ⟨L, r, ?_⟩
  rintro T g ⟨pt0, e⟩
  have drop (z : A (chain p k [x,y])) (hz : A.pull pt0 z = 0) :
      A.pull g (A.pull (fst ..) z) = 0 := by
    rw [← A.pull_comp, e, A.pull_comp, hz, map_zero]
  rw [c1_pull, c, A.pull_comp, c1_pull, ink_cost, map_add, map_add, seam_glue,
    map_add, map_add, map_add, map_neg, drop, drop]
  · rw [add_zero, neg_zero, zero_add, two_smul]
  · exact annuls _ _
  · exact annuls _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Vitrine
