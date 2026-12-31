module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.YachtParcel
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.NormalChartedAPI
public import OAI.NumberTheory.Langlands.AG.WP.Normal
public import OAI.NumberTheory.Langlands.AG.WP.Geometry
public import OAI.NumberTheory.Langlands.AG.Ample
import OAI.NumberTheory.Langlands.AG.Space.Lift
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.Formula
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.AlgebraicGeometry.Langlands.Morphisms
import OAI.NumberTheory.Langlands.AG.Coin

/-! # Geometry of yacht parcel -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory QC

namespace ParcelProof

variable {k : Type} [Field k] {ι : Type} {E : ι → QC (pt k)}

structure Box (Y : Space k) (d : ℕ) : Prop where
  proper : Proper (toPt Y)
  pure : PureDim Y d
  normal : NormalP Y

def Rig {Z : Space k} (G : GD Z) (L : QC.Line Z) : Prop :=
  ∃ M : ELine G, M.val = L

def Banner (L : QC.Line (DirSpace E)) : Prop :=
  ∀ {Z : Space k} (G : GD Z) (f : Z ⟶ DirSpace E)
    (_ : ∀ i, Rig G ((DirSpace.O1 E i).pull f)), Rig G (L.pull f)

variable {X Y : Space k} {d : ℕ}

lemma Box.iso (j : X ⟶ pt k) [IsIso j] : Box X 0 := by
  have e : j = toPt X := Subsingleton.elim ..
  subst j
  have op := OpenImm.of_isIso (toPt X)
  have p := Proper.of_isIso (toPt X)
  exact ⟨p, (fibersPureDim_toPt_iff
    p.finiteType.locallyFiniteType.locallyFiniteExpansion 0).mp op.etale.fibersPureDim,
    (NormalP.pt k).openImm op⟩

lemma Box.over (h : Box Y d) {f : X ⟶ Y} (hp : Proper f) (hf : Flat f)
    {m} (hm : FibersPureDim f m) (n : NormalP X) : Box X (m + d) := by
  have p := hp.comp h.proper
  exact ⟨p, hf.pureDim hp.finiteType.locallyFiniteType.locallyFiniteExpansion
    p.finiteType.locallyFiniteType.locallyFiniteExpansion
    h.proper.finiteType.locallyFiniteType.locallyFiniteExpansion hm h.pure, n⟩

variable [AmpleAPI] [Grass.API]

lemma sailStuff [fi : Fintype ι] {n : ι → ℕ} (b : ∀ i, (E i).HasRank (n i)) :
    Box (DirSpace E) (∑ i, (n i - 1)) ∧
      ∃ L : QC.Line (DirSpace E), Banner L ∧ RelAmple (DirSpace.π E) L := by
  classical
  induction ι, fi using wide.inductionF with
  | empty =>
    have a : Affine (DirSpace.π E) := Affine.of_isIso _
    refine ⟨by simpa using Box.iso (DirSpace.π E),
      QC.Line.one _, fun G f _ => ⟨.one _, rfl⟩, a.quasiAffine.relAmple_one⟩
  | step ι ih =>
    let i : ι := Classical.ofNonempty
    obtain ⟨hx, L, g, a⟩ := ih i (E := fun j => E j) (n := fun j => n j) (fun j => b j)
    let F := fun i => Grass.π (E i) 1
    have sq := wide.isPullback F i
    have bi := (b i).isBundle
    have sm := (Grass.smooth_π bi 1).base sq
    constructor
    · have e : n i - 1 + ∑ j : wide.Tail i, (n j - 1) = ∑ i, (n i - 1) := by
        simpa [(default : {x // x = i}).property] using
          Fintype.sum_subtype_add_sum_subtype (· = i) (fun j => n j - 1)
      rw [← e]
      exact hx.over ((Grass.proper_π bi.isFinite 1).base sq) sm.flat
        (by simpa using (Grass.fibersPureDim_π (b i) 1).base sq) (hx.normal.smooth sm)
    · refine ⟨(DirSpace.O1 E i).mul (L.pull (wide.tail F i)), ?_, ?_⟩
      · intro Z G f h
        obtain ⟨A, a⟩ := h i
        obtain ⟨B, b⟩ := g G (f ≫ wide.tail F i) (fun j => h j)
        refine ⟨A.mul B, ?_⟩
        change A.val.mul B.val = _
        rw [a, b]
        rfl
      · exact (ProjB.relAmple_O1 bi.isFinite).pb_mul a sq

def Flag [Fintype ι] {w : WP.Weights ι} (L : QC.Line (DirSpace.peak w E)) : Prop :=
  ∀ {Z : Space k} (G : GD Z) (f : Z ⟶ DirSpace.peak w E)
    (_ : ∀ i, Rig G ((DirSpace.O1 E i).pull (f ≫ WP.π w _)))
    (_ : Rig G ((WP.line w _).pull f)), Rig G (L.pull f)

lemma peakStuff [WP.API] [WP.NormalAPI] [Fintype ι] {n : ι → ℕ}
    (w : WP.Weights ι) (b : ∀ i, (E i).HasRank (n i)) :
    Box (DirSpace.peak w E) (Fintype.card ι + ∑ i, (n i - 1)) ∧
      ∃ L : QC.Line (DirSpace.peak w E), Flag L ∧ RelAmple (toPt _) L := by
  obtain ⟨hx, L, g, a⟩ := sailStuff b
  have o (i) := (DirSpace.O1 E i).isLine
  have c (i) := (o i).isBundle
  have h := WP.geometry w c
  constructor
  · exact hx.over h.proper_π h.flat_π (by simpa using h.pure_π o)
      (WP.normal w c hx.normal)
  obtain ⟨m, hm⟩ := (h.relAmple.eventually_comp a).exists
  refine ⟨_, ?_, hm⟩
  intro Z G f u v
  obtain ⟨A, e⟩ := v
  obtain ⟨B, q⟩ := g _ (f ≫ WP.π w _) u
  refine ⟨A.mul (B.pow m), ?_⟩
  change A.val.mul (B.val.pow m) = _
  rw [e, q]
  rfl

end ParcelProof

namespace ParcelProof

variable {R : Roster} [ChartedAPI R.k] [ChartedNormalizationAPI R.k] [AmpleAPI]

lemma Box.perf {X : Space R.k} {d : ℕ} (h : Box X d) {L : QC.Line X}
    (a : RelAmple (toPt X) L) :
    Parcel (X.perfection R.p) d ∧ RelAmple (toPt _) (L.pull (perfection.proj R.p X)) := by
  have p : ProjMap (toPt X) := ⟨h.proper, L, a⟩
  have := (a.ample .pt).qcSepScheme
  have : QP X := ⟨p.quasiProjMap⟩
  have pp : IsPerfect R.p (pt R.k) := ⟨fun _ => Function.bijective_id⟩
  exact ⟨{
    pqp := this.perfection _
    proper := (p.pqpProper R.p).comp
      (.of_isIso (perfection.proj R.p (pt R.k)))
    pure := h.pure.of_homeo (PerfectEquiv.proj _ _).isHomeomorph.homeomorph.symm
    normal := h.normal.perfection _
  }, a.pull (perfection.affine_proj R.p X).quasiAffine⟩

end ParcelProof
open ParcelProof

variable {R : Roster} (S : Shape R)

lemma Shape.rank_sail (i : S.Panel) : (S.sailForms i).HasRank (S.panelDim i) := by
  have e : Fintype.card (S.Seat i) = S.panelDim i := ((S.profile i.1).step i.2).card_upperIdx
  rw [← e]
  exact QC.hasRank_column (pt R.k) (S.Seat i)

private lemma sail_add (pos : ∀ i, 0 < S.panelDim i) :
    Fintype.card S.Panel + ∑ i, (S.panelDim i - 1) = S.dim := by
  have c : Fintype.card S.Panel = ∑ _ : S.Panel, (1 : ℕ) := by simp
  rw [c, ← Finset.sum_add_distrib, ← S.sum_panelDim]
  exact Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (pos i)

variable [Grass.API] [AmpleAPI] [WP.API] [WP.NormalAPI]
  [ChartedAPI R.k] [ChartedNormalizationAPI R.k]

theorem parcelLaw : ParcelAPI S where
  sail pos := by
    obtain ⟨hx, L, _, a⟩ := sailStuff S.rank_sail
    rw [Shape.sailDim, ← sail_add S pos, Nat.add_sub_cancel_left]
    exact (Box.perf (R := R) hx a).1
  yacht pos f := by
    obtain ⟨hx, L, _, a⟩ := peakStuff f.w S.rank_sail
    rw [sail_add S pos] at hx
    exact (Box.perf (R := R) hx a).1
  towel pos {f} w := by
    obtain ⟨hx, L, B, a⟩ := sailStuff S.rank_sail
    obtain ⟨hy, M, C, b⟩ := peakStuff f.w S.rank_sail
    constructor
    · exact ⟨_, (Box.perf (R := R) hx a).2,
        B w.wind.gd (prod.snd ≫ S.sailProj) (fun i => ⟨(w.plume i).line, rfl⟩)⟩
    · exact ⟨_, (Box.perf (R := R) hy b).2, C w.hull.gd (prod.snd ≫ f.yachtProj)
        (fun i => ⟨(w.plume i).line.pull w.equiv.map, rfl⟩) ⟨w.cloth.line, rfl⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
