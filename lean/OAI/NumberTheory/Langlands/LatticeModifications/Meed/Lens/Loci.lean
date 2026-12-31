module

public import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Lens
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action.Margin.Locus
public import OAI.NumberTheory.Langlands.AG.GD.Discrete

/-! # Loci without strict equivariance -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Meed
open AG Space _root_.OAI.NumberTheory.Langlands.Witt Hasse CategoryTheory

variable {p n : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  {X : Space k} {G : GD X} {s : GhostSystem p G n}

namespace Lens
variable (F : Lens p X n) (M : s.Lat) {Y : Space k} {H : GD Y}
  {f : Y ⟶ X} (u : H.Map G f) {D b : ℕ}

def pull (f : Y ⟶ X) : Lens p Y n where
  mat y := F.mat (f.app y)
  map _ _ := by rw [F.map, f.naturality]

variable (s) in
/-- Strict compatibility on a single arrow. -/
def Sync {A : CommAlgCat.{0} k} [PerfectRing A p] (a : G.arr A) :=
  turn (s.mat a) (F.mat (G.src.app a)) = F.mat (G.tgt.app a)

variable (s) in
def Strict : Prop :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (a : G.arr A), F.Sync s a

variable {F M}

lemma sync_pull {A : CommAlgCat.{0} k} [PerfectRing A p] (a : H.arr A) :
    (F.pull f).Sync (s.pull u) a ↔ F.Sync s (u.arr.app a) := by
  rw [Sync, Sync, u.src, u.tgt]; rfl

lemma sync_id {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
    F.Sync s (G.id.app x) := by
  rw [Sync, G.src_id, G.tgt_id, s.mat_id, turn_id]

lemma Calm.pull (h : F.Calm M D) : (F.pull f).Calm (M.pull u) D := by
  intro A _ a
  have d := h (u.arr.app a)
  rw [defect, u.src, u.tgt] at d
  exact d

lemma Strict.calm (h : F.Strict s) : F.Calm M D := by
  intro A _ a
  rw [defect, h a, mul_inv_cancel]
  exact fun _ _ => Fleck.one _

def Strict.roll (h : F.Strict s) (D : ℕ) : Hasse.Action s D where
  T x := spin (F.mat x) D
  map _ _ := by rw [map_spin, F.map]
  act a := by rw [← h a, turn_spin, inv_mul_cancel_right]

lemma Margin.roll (hq : F.Margin M D b) (h : F.Strict s) :
    (h.roll D).Margin M b :=
  ⟨hq.pos, hq.point⟩

lemma Margin.pull (hq : F.Margin M D b) :
    (F.pull f).Margin (M.pull u) D b :=
  ⟨hq.pos, fun y => hq.point (f.app y)⟩

private lemma discrete : F.Strict (s.pull (G.fromDiscrete (𝟙 X))) := by
  intro A _ a
  exact (sync_pull (F := F) (G.fromDiscrete (𝟙 X)) a).mpr (sync_id a)

private lemma Margin.flat (hq : F.Margin M D b) :
    ((discrete (F := F) (s := s)).roll D).Margin (M.pull (G.fromDiscrete (𝟙 X))) b :=
  ⟨hq.pos, hq.point⟩

variable [FlagAPI]
lemma Margin.field (hq : F.Margin M D b) (σ : Sig b n)
    {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
    (x : X (CommAlgCat.of k K)) :
    Space.point x ⊥ ∈ F.locus M D σ ↔ (F.test M D x).HasSig σ :=
  hq.flat.locus_field x

lemma Margin.partition (hq : F.Margin M D b) (t : X.Pt) :
    ∃! σ : Sig b n, t ∈ F.locus M D σ :=
  hq.flat.partition t

lemma Margin.locus_pull (hq : F.Margin M D b) (σ : Sig b n) :
    (F.pull f).locus (M.pull u) D σ = ptMap f ⁻¹' F.locus M D σ := by
  ext t
  obtain ⟨_, _, _, _, _, y, rfl⟩ := pointPerfect p t
  rw [Set.mem_preimage, ptMap_point, (hq.pull u).field, hq.field]
  rfl

lemma Margin.closed (hq : F.Margin M D b) {S : Set (Sig b n)} (h : IsLowerSet S) :
    IsClosed (⋃ σ ∈ S, F.locus M D σ) := by
  convert hq.flat.isClosed_stratum h using 1
  ext t
  have e (σ : Sig b n) : t ∈ F.locus M D σ ↔ hq.flat.stratum t = σ := hq.flat.mem_locus
  simp [e]

lemma Margin.stable (hq : F.Margin M D b) (h : F.Calm M D) (σ : Sig b n) :
    G.Stable (F.locus M D σ) := by
  intro t
  obtain ⟨_, _, _, _, _, a, rfl⟩ := pointPerfect p t
  rw [ptMap_point, ptMap_point, hq.field, hq.field]
  have aa := turn_arrow (F.mat (G.src.app a)) (M.atPt (G.src.app a)) (s.mat a) D
  erw [M.act a] at aa
  have ab := (h a).arrow
  rw [defect, inv_mul_cancel_right] at ab
  exact (flags.arrow (hq.point (G.src.app a)) aa).trans
    (flags.arrow (hq.point (G.tgt.app a)) ab).symm

end Lens
end OAI.NumberTheory.Langlands.LatticeModifications.Meed
