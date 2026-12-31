module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Gauge.Upgrade
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Law
public import OAI.NumberTheory.Langlands.OfCategoryIndependent
public import OAI.NumberTheory.Langlands.WireSys.RankHom
import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Gauge.GaugeRec
import OAI.NumberTheory.Langlands.Meter.Pull
import OAI.NumberTheory.Langlands.RankHomLimit

/-!
# Recurrence upgrade for spindles

From the lattice law on plain cuts we get the Upgrade property:
for a clear edge any solution on plain cuts is on clear cuts.
We work first with the sublattice of plain cuts, then transfer
to the raw lattice.
-/

noncomputable section

open Set
open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Gauge


variable {L M : Type} [Lattice L] [BoundedOrder L] [MetricSpace L]
    [Lattice M] [BoundedOrder M] [MetricSpace M] {p : Set L} {d : Set M}

namespace Part

def Core (_ : Part p) : Type := {x // x ∈ p}

variable (hp : Part p)

instance : Lattice hp.Core := Subtype.lattice (fun {_ _} ↦ hp.sup) (fun {_ _} ↦ hp.inf)

instance : BoundedOrder hp.Core := Subtype.boundedOrder hp.bot hp.top

instance : MetricSpace hp.Core := inferInstanceAs (MetricSpace {x // x ∈ p})

variable [Ranked L]

instance : Ranked hp.Core where
  rk x := rk x.1
  rk_strictMono := fun _ _ h ↦ rk_strictMono h
  rk_sup_add_rk_inf x y := rk_sup_add_rk_inf x.1 y.1

instance [RankMetric L] : RankMetric hp.Core where
  dist_eq_rdist x y := RankMetric.dist_eq_rdist x.1 y.1

open scoped RankMetric in
instance [RankMetric L] [RankCC L] : RankCC hp.Core :=
  letI : CompleteSpace hp.Core := hp.closed.completeSpace_coe
  RankMetric.rankCC_of_completeSpace _

def incl : RankHom hp.Core L where
  toFun x := x.1
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_bot' := rfl
  map_top' := rfl
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' _ := (one_mul _).symm

end Part

def subSide (hp : Part p) (hd : Part d) (f : BoundedLatticeHom L M) (hf : MapsTo f p d) :
    BoundedLatticeHom hp.Core hd.Core where
  toFun x := ⟨f x.1, hf x.2⟩
  map_bot' := Subtype.ext (map_bot f)
  map_top' := Subtype.ext (map_top f)
  map_sup' x y := Subtype.ext (map_sup f x.1 y.1)
  map_inf' x y := Subtype.ext (map_inf f x.1 y.1)

variable [Ranked L] [Ranked M] [RankMetric L] [RankMetric M] [RankCC L] [RankCC M]
    {G : Type} [Group G] [TopologicalSpace G] [PolishSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]

theorem upgrade_part {P : IndepPair L L M} {r : Meter M G}
    (hp : Part p) (hd : Part d)
    (hL : 0 < rk (⊤ : L))
    (hp' : ∀ {x y}, x ∈ p → y ∈ p → P.rect x y ∈ d)
    (hr : Cells d r)
    {ι : Type} (f : ι → RankHom hp.Core L) (g : ι → RankHom hd.Core M)
    (hf : ∀ i, (f i).scale = 1)
    (hc : ∀ (i : ι) (x y : hp.Core) (z : hd.Core), z.1 = P.rect x.1 y.1 →
      g i z = P.rect (f i x) (f i y))
    (hfix : ∀ (i : ι) t (z : hd.Core), z.1 = r.cell t → g i z = z.1) :
    Upgrade P r p (hp.incl '' warm f) := by
  let Q : IndepPair hp.Core hp.Core hd.Core := {
    left := subSide hp hd P.left fun x hx ↦ by simpa using hp' hx hp.top
    right := subSide hp hd P.right fun x hx ↦ by simpa using hp' hp.top hx
    rk_inf x y := P.rk_inf x.1 y.1
  }
  have hi : Compat Q P hp.incl hd.incl := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hc' (i) : Compat Q P (f i) (g i) := by
    constructor
    · intro x
      rw [← Q.rect_top, hc i x ⊤ _ rfl, map_top, P.rect_top]
    · intro x
      rw [← Q.top_rect, hc i ⊤ x _ rfl, map_top, P.top_rect]
  obtain ⟨s, rfl⟩ := Meter.exists_push (m := r) (f := hd.incl) (show (0:ℝ) < 1 by norm_num)
    (fun t _ ↦ ⟨⟨_, hr t⟩, rfl⟩)
  have hu : Upgrade Q s univ (warm f) :=
    upgrade_warm hL hc' hf fun i j t ↦ by rw [hfix i t _ rfl, hfix j t _ rfl]
  have he : hp.incl '' univ = p := by
    ext x
    exact ⟨by rintro ⟨y, _, rfl⟩; exact y.2, fun h ↦ ⟨⟨_, h⟩, trivial, rfl⟩⟩
  simpa only [he] using hu.image hi rfl rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Gauge

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open Spec.Gauge ArithmeticIntersections

variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
    {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
    {X : Clear U R}

public theorem rectAmber {Y : Clear U R} (x : Sb (amber U R X)) (y : Sb (amber U R Y)) :
    ((amber U R).wireSys.pair X Y).rect x y = x.tensor y := by
  rw [WireSys.pair_rect, TFun.wireSys_rect, amber_mul, IsoA.refl_hom]
  exact Mor.aid_push _

omit [Serre.Available.{0}] in
public theorem rectRaw {C : Ac} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
    {X Y : C} (x : Sb X) (y : Sb Y) :
    ((WireSys.ofCategory C).pair X Y).rect x y = x.tensor y :=
  TensorPP.ofCategory_rect C x y

namespace Law

variable (h : Law U D)

include h

lemma turn_moved_aux (z) {x : Sb (amber U R X)} (hx : Plain D x) :
    Moved D z x (turn D z x) :=
  (h.moved ..).mpr ⟨hx, rfl⟩

lemma part (X : Clear U R) : Spec.Gauge.Part {x : Sb (amber U R X) | Plain D x} where
  closed := h.closed _
  bot := ((h.moved ..).mp (h.fixed 1 ⟨_, AF.sub_bot _⟩)).1
  top := ((h.moved ..).mp (h.fixed 1 ⟨_, AF.sub_top _⟩)).1
  sup hx hy := ((h.moved ..).mp (h.sup (h.turn_moved_aux 1 hx) (h.turn_moved_aux 1 hy))).1
  inf hx hy := ((h.moved ..).mp (h.inf (h.turn_moved_aux 1 hx) (h.turn_moved_aux 1 hy))).1

def motion (X : Clear U R) (z : I → TimeGroup G) :
    RankHom (h.part X).Core (Sb (amber U R X)) where
  toFun x := turn D z x.1
  map_bot' := ((h.moved ..).mp (h.fixed z ⟨_, AF.sub_bot _⟩)).2
  map_top' := ((h.moved ..).mp (h.fixed z ⟨_, AF.sub_top _⟩)).2
  map_sup' x y :=
    ((h.moved ..).mp (h.sup (h.turn_moved_aux z x.2) (h.turn_moved_aux z y.2))).2
  map_inf' x y :=
    ((h.moved ..).mp (h.inf (h.turn_moved_aux z x.2) (h.turn_moved_aux z y.2))).2
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := by rw [one_mul]; exact (h.rk_move (h.turn_moved_aux z x.2)).symm

lemma eq_warm :
    {x : Sb (amber U R X) | ClearCut x} = (h.part X).incl '' warm (h.motion X) := by
  ext x
  constructor
  · intro hx
    have hp := ((h.moved ..).mp (h.fixed 1 hx)).1
    exact ⟨⟨x, hp⟩, (Set.finite_singleton x).totallyBounded.subset
      (range_subset_iff.mpr fun z ↦ ((h.moved ..).mp (h.fixed z hx)).2), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact h.clear y.2 hy

variable {K : Type} [Group K] [TopologicalSpace K] [CompactSpace K] [PolishSpace K]
    [MeasurableSpace K] [BorelSpace K]

/-- Recurrence upgrade: with a clear edge, solution cells that are plain are clear. -/
public theorem upgrade [LengthComplete (Raw U R)]
    {Q : IndepPair (Sb (amber U R X)) (Sb (amber U R X)) (Sb (amber U R (X ⊗ₒ X)))}
    (hQ : ∀ x y, Q.rect x y = x.tensor y)
    (hx : 0 < rk (⊤ : Sb (amber U R X)))
    {r : Meter (Sb (amber U R (X ⊗ₒ X))) K} (hr : ∀ t, ClearCut (r.cell t)) :
    Upgrade Q r {x | Plain D x} {x | ClearCut x} := by
  rw [h.eq_warm]
  refine upgrade_part (h.part X) (h.part _) hx ?_ ?_ (h.motion X) (h.motion _)
    (fun _ ↦ rfl) ?_ ?_
  · intro _ _ ha hb
    rw [hQ]
    exact ((h.moved ..).mp (h.rect (h.turn_moved_aux 1 ha) (h.turn_moved_aux 1 hb))).1
  · intro t
    exact ((h.moved ..).mp (h.fixed 1 (hr t))).1
  · intro i x y z hz
    change turn D i z.1 = Q.rect (turn D i x.1) (turn D i y.1)
    rw [hz, hQ, hQ]
    exact ((h.moved ..).mp (h.rect (h.turn_moved_aux i x.2) (h.turn_moved_aux i y.2))).2
  · intro i t z hz
    change turn D i z.1 = z.1
    rw [hz]
    exact ((h.moved ..).mp (h.fixed i (hr t))).2

end Law
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
