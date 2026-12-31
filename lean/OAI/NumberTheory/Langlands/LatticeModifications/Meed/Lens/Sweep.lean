module

public import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Lens.Loci
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair.Gauge
public import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Cord
public import OAI.NumberTheory.Langlands.AG.GD.Permit

/-! # Sweep out the defect -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Meed
open AG Space _root_.OAI.NumberTheory.Langlands.Witt Hasse _root_.CategoryTheory

variable {p n : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  {X : Space k} {G : GD X} {s : GhostSystem p G n}

namespace Lens
variable [PerfectRing k p] {F : Lens p X n} {M : s.Lat} {D b : ℕ}
  {A : CommAlgCat.{0} k}

/-- Arrow plus its target (for definitional conveniences). -/
abbrev tips (G : GD X) := pb (𝟙 X) G.tgt

variable (p G)

abbrev swept := tips G ×ₛ cord p k

abbrev base : swept p G ⟶ X := prod.fst ≫ pb.fst ..

abbrev clamp := G.restrictMap (base p G)

def start : X ⟶ swept p G where
  app {A} x := (⟨(x, G.id.app x), (G.tgt_id x).symm⟩, (0 : core p A))
  naturality f _ := Prod.ext (Subtype.ext (Prod.ext rfl (G.id.naturality ..)))
    (map_zero (core.map p f).hom).symm

variable {p G}

def walk (a : G.arr A) (t : core p A) : swept p G A := (⟨(G.tgt.app a, a), rfl⟩, t)

abbrev arc : swept p G ⟶ G.arr := prod.fst ≫ pb.snd ..

def time (y : swept p G A) : A := core.proj p A y.2

lemma time_map {B} (f : A ⟶ B) (y : swept p G A) :
    f (time y) = time ((swept p G).map f y) :=
  ConcreteCategory.congr_hom (core.map_proj p f).symm y.2

namespace Calm
variable (h : F.Calm M D) [PerfectRing A p]
include h

def factor (y : swept p G A) :=
  (h (arc.app y)).wipe (time y)

lemma factor_blur (y : swept p G A) :
    Blur (F.mat ((base p G).app y)) (M.atPt ((base p G).app y)) D (h.factor y) := by
  rw [show (base p G).app y = G.tgt.app (arc.app y) from y.1.property]
  exact (h _).blur _

lemma factor_map {B : CommAlgCat.{0} k} [PerfectRing B p] (f : A ⟶ B) (y : swept p G A) :
    matMap f.hom.toRingHom (h.factor y) = h.factor ((swept p G).map f y) := by
  rw [factor, factor, ← time_map]
  apply Fleck.map_fade
  rw [arc.naturality, defect, defect, map_mul, map_inv, map_turn, s.map, G.src.naturality,
      G.tgt.naturality, F.map, F.map]

/-- Modified Frobenius on the cylinder, using the arrow defect
and the time coordinate. -/
def sweep : Lens p (swept p G) n where
  mat y := h.factor y * F.mat ((base p G).app y)
  map f y := by rw [map_mul, h.factor_map, F.map, (base p G).naturality]

lemma sweep_def (y : swept p G A) :
    h.sweep.mat y = h.factor y * F.mat ((base p G).app y) := rfl

lemma arrow (y : swept p G A) :
    (F.test M D ((base p G).app y)).Arrow
      (h.sweep.test (M.pull (clamp p G)) D y) 1 :=
  (h.factor_blur y).arrow

lemma margin (hq : F.Margin M D b) :
    h.sweep.Margin (M.pull (clamp p G)) D b :=
  ⟨hq.pos, fun y => (h.arrow y).same_margin (hq.point _)⟩

lemma sweep_locus [FlagAPI] (hq : F.Margin M D b) (σ : Sig b n) :
    h.sweep.locus (M.pull (clamp p G)) D σ =
      ptMap (base p G) ⁻¹' F.locus M D σ := by
  ext t
  obtain ⟨_, _, _, _, _, y, rfl⟩ := pointPerfect p t
  rw [Set.mem_preimage, ptMap_point, hq.field, (h.margin hq).field]
  exact (h.arrow y).move_hasSig.symm

lemma sweep_zero (y : swept p G A) (e : time y = 0) :
    h.sweep.mat y = F.mat ((base p G).app y) := by
  rw [sweep_def, factor, e, Blur.wipe, Fleck.fade_zero, one_mul]

lemma sweep_start (x : X A) : h.sweep.mat ((start p G).app x) = F.mat x :=
  h.sweep_zero _ (map_zero (core.proj p A).hom)

lemma walk_zero (a : G.arr A) : h.sweep.mat (walk a 0) = F.mat (G.tgt.app a) :=
  h.sweep_zero _ (map_zero (core.proj p A).hom)

lemma walk_one (a : G.arr A) :
    h.sweep.mat (walk a 1) = turn (s.mat a) (F.mat (G.src.app a)) := by
  have e : time (walk (p := p) a 1) = 1 := map_one (core.proj p A).hom
  rw [sweep_def, factor, e, Blur.wipe, Fleck.fade_one]
  change F.defect s a * F.mat (G.tgt.app a) = _
  rw [defect, inv_mul_cancel_right]

end Calm
end Lens
end OAI.NumberTheory.Langlands.LatticeModifications.Meed
