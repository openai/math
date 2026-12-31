module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Accel.Circuit
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.StepBankPad
import OAI.NumberTheory.Langlands.AFExact

/-!
# Conductivity: the programmed kernel on an accelerated seed
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Accel

open scoped Ac
open DG _root_.CategoryTheory Filter Topology BUP

variable {I : Type} {U : UFrame I} {A : I → Ac.{0}}
  [∀ i, Tensor (A i)] [∀ i, Abel (A i)] [∀ i, Measured (A i)]
  [∀ i, TensorMeasured (A i)]
variable [Serre.Available.{0}]
variable {C : I → DGCat.{0}} [∀ i, Stable (C i)] {K : BUP U C}
  {s : Format} {b : Base (U.ranked A).cat}

variable {x : Station b s} {d : ∀ i, Device (A i) s (C i).triCat}
variable {a : Accel x K d} {ψ : ∀ i, (C i).triCat → ℝ}

local notation "P" => U.ranked A

namespace Circuit

variable (c : Circuit a ψ)

lemma up_scales : c.up.Scales 1 :=
  (devicePlan U d).send_scales c.q _ c.pass

abbrev spot {Y : b.cat.ac} {X : K.pre.Obj}
    (g : IsoA (a.acc Y) (K.cat.triCat.pack (K.ob X))) :
    IsoA (c.loc ((x.grid.eval s.box) Y)) (c.box.raw X) :=
  c.up.iso ((a.square.app Y).trans (a.box.onIso g))

namespace Live

variable {c} (l : c.Live)

abbrev rawD (X : K.pre.Obj) : Mor (c.box.raw X) (l.mu.raw X) :=
  c.q.map _ _ fun i => (c.f i).d.app _

lemma square {Y : b.cat.ac} {X : K.pre.Obj}
    (g : IsoA (a.acc Y) (K.cat.triCat.pack (K.ob X))) :
    l.delta.app Y ≫ₐ (l.mu.onIso g).hom =
      (c.spot g).hom ≫ₐ l.rawD X := by
  change (c.up.map _ ≫ₐ l.d.app (a.acc Y)) ≫ₐ _ =
    c.up.map (_ ≫ₐ _) ≫ₐ _
  rw [Mor.seq_assoc, l.carries.onIso, c.up.map_seq, Mor.seq_assoc,
    Gather.onIso_post]
  rfl

end Live

lemma aim (v : (P).cat) (X) (g : IsoA (a.acc (b.w v)) (K.cat.triCat.pack (K.ob X))) :
    (c.enter (x.box ⊗ₒ v)).inv ≫ₐ
      c.loc.map (x.seed.run s.box v).hom ≫ₐ (c.spot g).hom =
    c.up.map (a.identify v X g).hom := by
  change c.up.map _ ≫ₐ c.up.map _ ≫ₐ c.up.map _ = _
  rw [← c.up.map_seq, ← c.up.map_seq]
  rfl

namespace Live

variable {c} (l : c.Live)

private abbrev hit (v : (P).cat) :=
  (c.enter (x.box ⊗ₒ v)).inv ≫ₐ
    c.loc.map (x.seed.run s.box v).hom ≫ₐ l.delta.app (b.w v)

private lemma hit_ker (v : (P).cat) :
    (l.hit v).ker =
      c.q.sub _ fun i => (c.f i).prekernel (c.θ i) (v.rep i) := by
  obtain ⟨h,bv,g,epi,sq⟩ := c.realizes v
  have ep := c.up_scales.exact.map_epic epi
  have r : c.up.map (a.left c.θ h) ≫ₐ l.hit v ≫ₐ (l.mu.onIso g).hom =
      c.up.map (a.right c.θ h bv) ≫ₐ l.rawD _ := by
    unfold hit
    simp only [Mor.seq_assoc]
    rw [l.square, ← sq, c.up.map_seq, Mor.seq_assoc, ← c.aim]
    simp only [Mor.seq_assoc]
  calc
    _ = (c.up.map (a.left c.θ h)).push (c.up.map (a.right c.θ h bv) ≫ₐ l.rawD _).ker := by
      symm
      rw [← r, Mor.ker_seq, ep.push_pull, (l.mu.onIso g).hom_monic.ker_seq]
    _ = _ := by
      erw [left, right, ULPlan.sendFamily_map, ULPlan.sendFamily_map, rawD]
      erw [← c.q.map_seq, ← c.q.sub_ker, ← c.q.sub_push]
      rfl

private abbrev boost (c : Circuit a ψ) (v : (P).cat) :
    IsoA (c.up (a.realized (x.box ⊗ₒ c.bat ⊗ₒ v))) (c.outlet v) :=
  c.q.iso _ _ fun i => (c.f i).bridge.app (v.rep i)

private lemma through (v : (P).cat) :
    (boost c v).hom ≫ₐ l.run.cable.send v = l.hit (c.bat ⊗ₒ v) := by
  change _ ≫ₐ ((boost c v).inv ≫ₐ _) ≫ₐ _ = _
  rw [Mor.seq_assoc, ← Mor.seq_assoc (boost c v).hom, IsoA.hom_inv, Mor.aid_seq]

lemma kernel : l.run.cable.Kernel := by
  intro v
  calc
    _ = (boost c v).hom.push (l.hit (c.bat ⊗ₒ v)).ker := by
      rw [← through, Mor.ker_seq (boost c v).hom, (boost c v).hom_epic.push_pull]
    _ = c.raw.sub ((tRight v).sub
        ((P).sub c.p.wire fun i => (c.f i).p.cut)) := by
      rw [l.hit_ker, boost, ULPlan.iso_hom, ← ULPlan.sub_push, ← rep_right]
      refine Eq.trans ?_ ((P).sendFamily_sub c.q _ _ c.focus _ _).symm
      exact c.q.sub_congr (c.outlet v) fun i => (c.sound i).kernel (v.rep i)

end Live
end Circuit
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Accel
