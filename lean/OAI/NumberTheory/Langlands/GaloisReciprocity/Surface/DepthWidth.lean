module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.DepthAdd
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.BrakeFluid.DepthPilot
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Layer
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Independence of charge normalization

Changing slot widths and simultaneously changing the unit of the
table coordinates. Entry into the larger charge occupies a shorter
prefix of the slot; layers cut by the depth entries transport into
each other.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.BrakeFluid

open Tiles
open scoped NNReal

variable {K : Sky} {S : Static} {F : Surface K S}
variable {L : Shape K} {p : Pixel L} {A : Alphabet}
variable {d w v : ℝ}

/-- A pixel stretched from depth d to depth w. -/
structure Zoom (p : Pixel L) (d w : ℝ) where
  pos : 0 < w
  slot : Shape K
  cell : p.pane → Shape K
  partition : slot.Partition cell
  active : slot.Active
  panes : ∀ i, (cell i).Regular
  side : slot.side = L.side
  thick (z) : slot.thick z = w / d * L.thick z
  thick_cell (i z) : (cell i).thick z = w / d * (p.shape i).thick z
  mass : slot.mass = w / d * L.mass
  mass_cell (i) : (cell i).mass = w / d * (p.shape i).mass

namespace Zoom

abbrev pixel (z : Zoom p d w) : Pixel z.slot where
  pane := p.pane
  shape := z.cell
  partition := z.partition

theorem good (z : Zoom p d w) : Good z.pixel := ⟨z.active,z.panes⟩

theorem wt (z : Zoom p d w) (hd : 0 < d) (i) : z.pixel.wt i = p.wt i := by
  change (z.cell i).mass / z.slot.mass = _
  rw [z.mass_cell,z.mass,mul_div_mul_left _ _ (div_pos z.pos hd).ne']
  rfl

def base (g : Good p) (hd : 0 < d) : Zoom p d d where
  pos := hd
  slot := L
  cell := p.shape
  partition := p.partition
  active := g.active
  panes := g.panes
  side := rfl
  thick _ := by rw [div_self hd.ne',one_mul]
  thick_cell _ _ := by rw [div_self hd.ne',one_mul]
  mass := by rw [div_self hd.ne',one_mul]
  mass_cell _ := by rw [div_self hd.ne',one_mul]

end Zoom

theorem Laws.zoom (h : Laws F) (g : Good p) (hd : 0 < d) (hw : 0 < w) :
    Nonempty (Zoom p d w) := by
  let r : ℝ≥0 := ⟨w/d, (div_pos hw hd).le⟩
  let slot : Shape K → Shape K := fun X => ⟨X.side, r • X.thick⟩
  have mass (X) : (slot X).mass = w / d * X.mass := X.side.mass_smul _ _
  have thick (X z) : (slot X).thick z = w / d * X.thick z := rfl
  have reg (X : Shape K) (a : X.Regular) : (slot X).Regular := h.energy.regular_smul _ a
  refine ⟨⟨hw,slot L,fun i => slot (p.shape i), ?_, ⟨reg _ g.active.reg, (mass L).symm ▸
    mul_pos (div_pos hw hd) g.active.pos⟩, fun i => reg _ (g.panes i),rfl,
    thick L, fun i => thick _,mass L,fun i => mass _⟩⟩
  refine ⟨p.partition.side,?_,?_⟩
  · intro i
    filter_upwards [p.partition.mask i] with z hz
    rw [thick,thick]
    intro a
    rw [hz (right_ne_zero_of_mul a)]
  · filter_upwards [p.partition.ae] with z hz
    simp_rw [thick]
    rw [hz,Finset.mul_sum]

namespace Laws
variable (h : Laws F)
include h

theorem all_layers (p : Pixel L) (x : p.pane → S.Flag A) :
    F.deep p x = ⨆ i, F.into (p.partition.mask i).starts (F.layer (p.shape i) (x i)) := by
  apply eq_of_forall_ge_iff
  intro v
  rw [(p.split h.slots).le_iff, iSup_le_iff]
  simp only [h.slots.proj_deep,h.slots.into_le]
  rfl

theorem zoom_pilot (z : Zoom p d w) (z' : Zoom p d v) (hw : w ≤ v)
    (x : p.pane → S.Flag A) (hx : ∀ i, (x i).InRange 0 1) :
    pilot F z'.pixel A (fun i => (x i).scale (w/v)) =
      (pilot F z.pixel A x).scale (w/v) := by
  have ratio (t : ℝ) : w / d * t = (w/v) * (v / d * t) := by
    rw [← mul_assoc, ← mul_div_assoc,div_mul_cancel₀ _ z'.pos.ne']
  have q : w/v ∈ Set.Icc 0 1 :=
    ⟨(div_pos z.pos z'.pos).le,(div_le_one z'.pos).mpr hw⟩
  have cut {X Y : Shape K} (e : ∀ a, X.thick a = (w/v) * Y.thick a) : X.Starts Y :=
    .of_forall fun a => (e a).trans_le (mul_le_of_le_one_left (Y.thick.nonneg a) q.2)
  have main : z.slot.Starts z'.slot :=
    cut (fun a => by rw [z.thick,z'.thick,← ratio])
  have part (i a) : (z.cell i).thick a = (w/v) * (z'.cell i).thick a := by
    rw [z.thick_cell,z'.thick_cell, ← ratio]
  have mass : z.slot.mass / z'.slot.mass = w/v := by
    rw [div_eq_iff z'.active.pos.ne',z.mass,z'.mass,← ratio]

  have e := h.response.resp_into z.active z'.active main (z.side.trans z'.side.symm)
    (F.deep z.pixel x)
  rw [mass] at e
  refine Eq.trans (congrArg F.resp ?_) e
  rw [h.all_layers,h.all_layers,h.slots.into_iSup]
  refine iSup_congr fun i => ?_
  have part_map := h.slots.into_layer q (cut (part i)) (.of_forall (part i)) (x i) (hx i)
  change F.into _ (F.layer (z'.cell i) _) = _
  rw [← part_map, ← h.slots.into_trans, ← h.slots.into_trans]

end Laws

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.BrakeFluid

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.BrakeFluid

open Tiles

variable {K : Sky} {S : Static} {F : Surface K S}
variable {L : Shape K} {p : Pixel L} {A B C : Alphabet}
variable {d w v a b t : ℝ}

section
variable {T : Type} [CompleteLattice T] [Ranked T] [CutOK T]

/-- Read a table pump coordinate at width w, floor a. -/
def read (w a : ℝ) (x : Score2 T) : Score2 T := (x.scale w).addConst a

/-- Invert reading. -/
def write (w a : ℝ) (x : Score2 T) : Score2 T := (x.addConst (-a)).scale (w⁻¹)

theorem rw_back (hw : 0 < w) (a : ℝ) (x : Score2 T) :
    read w a (write w a x) = x := by
  apply Score2.toScore_injective
  simp only [read,write,Score2.toScore_addConst,Score2.toScore_scale,
    Score.scale_scale _ (inv_nonneg.mpr hw.le) hw.le, mul_inv_cancel₀ hw.ne',
    Score.scale_one,Score.addConst_addConst,neg_add_cancel,Score.addConst_zero]

theorem wr_back (hw : 0 < w) (a : ℝ) (x : Score2 T) :
    write w a (read w a x) = x := by
  apply Score2.toScore_injective
  simp only [read,write,Score2.toScore_addConst,Score2.toScore_scale,
    Score.addConst_addConst,add_neg_cancel, Score.addConst_zero,
    Score.scale_scale _ hw.le (inv_nonneg.mpr hw.le), inv_mul_cancel₀ hw.ne', Score.scale_one]

theorem widen (hw : 0 < w) (hv : 0 < v) (a b : ℝ) (x : Score2 T) :
    read v b (read (w/v) ((a-b)/v) x) = read w a x := by
  apply Score2.toScore_injective
  have r := x.realizes
  exact ((((r.scale (div_pos hw hv).le).addConst _).scale hv.le).addConst _).eq_of
    ((r.scale hw.le).addConst _) fun t => by field_simp; ring

theorem combine (hw : 0 < w) (a b : ℝ) (x y : Score2 T) :
    read w (a+b) (x+y) = read w a x + read w b y := by
  apply Score2.toScore_injective
  have r := x.realizes_fst y.toScore
  have s := x.realizes_snd y.toScore
  exact (((r.add s).scale hw.le).addConst _).eq_of
    (((r.scale hw.le).addConst _).add ((s.scale hw.le).addConst _)) fun _ => by ring

theorem read_le {x y : Score2 T} (h : x ≤ y) : read w a x ≤ read w a y := by
  rw [read,read,translate,translate]
  exact sum_mono (Score.scale_mono h _) le_rfl

theorem write_le {x y : Score2 T} (h : x ≤ y) : write w a x ≤ write w a y := by
  rw [write,write,translate,translate]
  exact Score.scale_mono (sum_mono h le_rfl) _

theorem wr_range (hw : 0 < w) (hab : b ≤ a+w*t) {x : Score2 T} (hx : x.InRange a b) :
    (write w a x).InRange 0 t :=
  ((hx.addConst (-a)).scale (inv_nonneg.mpr hw.le)).mono (by simp)
    (by rw [inv_mul_le_iff₀ hw]; linarith)

theorem read_shift (w a t : ℝ) (x : Score2 T) :
    (read w a x).addConst t = read w (a+t) x :=
  Score2.addConst_addConst ..

end

theorem run_read (R : Rack) (q : Port A B) (w a : ℝ) (x : R.Flag A) :
    R.run q (read w a x) = read w a (R.run q x) := by simp [read,translate]

theorem rank_read (R : Rack) (r : R.rank = 1) (hw : 0 < w) (a : ℝ) (x : R.Flag A) :
    rk (read w a x) = w * rk x + a := by
  rw [Score2.rk_eq, Score2.rk_eq,read,Score2.mean_addConst,Score2.toScore_scale,
    Score.mean_scale _ hw.le,Rack.rk_top,r,one_mul]

/-- Activation entry at chart (floor a, zoom z). -/
def Entry (F : Surface K S) (z : Zoom p d w) (a : ℝ)
    (x : p.pane → S.Flag A) (y : F.board.Flag A) : Prop :=
  ∃ u : p.pane → S.Flag A, (∀ i, (u i).InRange 0 1) ∧
    x = (fun i => read w a (u i)) ∧ y = read w a (pilot F z.pixel A u)

/-- Forced output if any chart fits the table. -/
def dynamo (F : Surface K S) (p : Pixel L) (d : ℝ) (A)
    (x : p.pane → S.Flag A) : F.board.Flag A :=
  Classical.epsilon (fun y => ∃ w, ∃ z : Zoom p d w, ∃ a, Entry F z a x y)

namespace Laws
variable {x : p.pane → S.Flag A} {y y' : F.board.Flag A}
variable (h : Laws F) (g : Good p) (hd : 0 < d)
include h

/-- Entry independent under enlarging the chart. -/
theorem enlarge (z : Zoom p d w) (z' : Zoom p d v)
    (hb : b ≤ a) (hv : a+w ≤ b+v) (e : Entry F z a x y) : Entry F z' b x y := by
  obtain ⟨u,hu,rfl,rfl⟩ := e
  have c := (div_pos z.pos z'.pos).le
  have n := div_nonneg (sub_nonneg.mpr hb) z'.pos.le
  have lim : w/v + (a-b)/v ≤ 1 := by rw [← add_div,div_le_one z'.pos]; linarith
  have hi (i) : ((u i).scale (w/v)).InRange 0 (w/v) :=
    ((hu i).scale c).mono (by simp) (by simp)
  refine ⟨fun i => read (w/v) ((a-b)/v) (u i),
    fun i => ((hi i).addConst _).mono (add_nonneg le_rfl n) lim,
    funext (fun i => (widen z.pos z'.pos a b _).symm),?_⟩
  unfold read
  rw [h.shift z'.good c n lim _ hi,h.zoom_pilot z z' (by linarith) u hu]
  exact (widen z.pos z'.pos a b _).symm

include g hd

theorem unique (z : Zoom p d w) (z' : Zoom p d v)
    (e : Entry F z a x y) (e' : Entry F z' b x y') : y = y' := by
  have m := min_le_left a b
  have m' := min_le_right a b
  have r := le_max_left (a+w) (b+v)
  have r' := le_max_right (a+w) (b+v)
  have pos : 0 < max (a+w) (b+v) - min a b := by linarith [z.pos]
  obtain ⟨j⟩ := h.zoom g hd pos
  obtain ⟨u,_,hx,rfl⟩ := h.enlarge z j m (by linarith) e
  obtain ⟨u',_,hx',rfl⟩ := h.enlarge z' j m' (by linarith) e'
  have eq : u = u' := by
    funext i
    simpa only [wr_back pos] using
      congrArg (write (max (a+w) (b+v)-min a b) (min a b)) (congrFun (hx.symm.trans hx') i)
  rw [eq]

theorem entry (z : Zoom p d w) (a : ℝ) (e : Entry F z a x y) :
    dynamo F p d A x = y := by
  have ex : ∃ y, ∃ v, ∃ z' : Zoom p d v, ∃ b, Entry F z' b x y := ⟨_,_,_,_,e⟩
  obtain ⟨_,z',_,e'⟩ := Classical.epsilon_spec ex
  exact h.unique g hd z' z e' e

theorem display (z : Zoom p d w) (a : ℝ) (u : p.pane → S.Flag A)
    (hu : ∀ i, (u i).InRange 0 1) :
    dynamo F p d A (fun i => read w a (u i)) = read w a (pilot F z.pixel A u) :=
  h.entry g hd z a ⟨u,hu,rfl,rfl⟩

end Laws

private lemma bounds (x : p.pane → S.Flag A) (hx : x ∈ Pool S p A) :
    ∃ a b, ∀ i, (x i).InRange a b := by
  choose f g h using hx
  obtain ⟨a,ha⟩ := (Set.finite_range f).bddBelow
  obtain ⟨b,hb⟩ := (Set.finite_range g).bddAbove
  exact ⟨a,b,fun i => (h i).mono (ha (Set.mem_range_self i)) (hb (Set.mem_range_self i))⟩

namespace Laws
variable (h : Laws F) (g : Good p) (hd : 0 < d)
include h g hd

private theorem pair (x : p.pane → S.Flag A) (hx : x ∈ Pool S p A)
    (y : p.pane → S.Flag B) (hy : y ∈ Pool S p B) :
    ∃ w a, ∃ _ : Zoom p d w, ∃ (u : p.pane → S.Flag A) (v : p.pane → S.Flag B),
      (∀ i, (u i).InRange 0 (1/2)) ∧ (∀ i, (v i).InRange 0 (1/2)) ∧
      x = (fun i => read w a (u i)) ∧ y = (fun i => read w a (v i)) := by
  obtain ⟨j,k,p₁⟩ := bounds x hx
  obtain ⟨j',k',p₂⟩ := bounds y hy
  let a := min j j'
  let w := max (2*(max k k'-a)) 1
  have mx : 2*(max k k'-a) ≤ w := le_max_left _ _
  have hw : 0 < w := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨z⟩ := h.zoom g hd hw
  refine ⟨w,a,z,fun i => write w a (x i),fun i => write w a (y i),?_,?_,?_,?_⟩
  · intro i
    exact wr_range hw (by linarith [le_max_left k k']) ((p₁ i).mono (min_le_left _ _) le_rfl)
  · intro i
    exact wr_range hw (by linarith [le_max_right k k']) ((p₂ i).mono (min_le_right _ _) le_rfl)
  · exact funext (fun i => (rw_back hw a _).symm)
  · exact funext (fun i => (rw_back hw a _).symm)

private theorem single (x : p.pane → S.Flag A) (hx : x ∈ Pool S p A) :
    ∃ w a, ∃ _ : Zoom p d w, ∃ (u : p.pane → S.Flag A),
      (∀ i, (u i).InRange 0 1) ∧ x = (fun i => read w a (u i)) := by
  obtain ⟨w,a,z,u,_,hu,_,e,_⟩ := h.pair g hd x hx x hx
  exact ⟨w,a,z,u,fun i => (hu i).mono le_rfl (by norm_num),e⟩

theorem dynamo_run (q : Port A B) (x : p.pane → S.Flag A) (hx : x ∈ Pool S p A) :
    dynamo F p d B (fun i => S.run q (x i)) = F.board.run q (dynamo F p d A x) := by
  obtain ⟨w,a,z,u,hu,rfl⟩ := h.single g hd x hx
  simp_rw [run_read]
  rw [h.display g hd z a u hu,
    h.display g hd z a _ (fun i => S.run_inRange q (hu i)),
    run_read, h.run z.good q u]

theorem dynamo_add {q : Port A C} {r : Port B C} (ha : q.Apart r)
    (x : p.pane → S.Flag A) (hx : x ∈ Pool S p A)
    (y : p.pane → S.Flag B) (hy : y ∈ Pool S p B) :
    dynamo F p d C (fun i => S.run q (x i) + S.run r (y i)) =
      F.board.run q (dynamo F p d A x) + F.board.run r (dynamo F p d B y) := by
  obtain ⟨w,a,z,u,v,hu,hv,rfl,rfl⟩ := h.pair g hd x hx y hy
  have hs (i) : (S.run q (u i) + S.run r (v i)).InRange 0 1 :=
    ((S.run_inRange q (hu i)).add (S.run_inRange r (hv i))).mono (by simp) (by norm_num)
  rw [h.display g hd z a u (fun i => (hu i).mono le_rfl (by norm_num)),
    h.display g hd z a v (fun i => (hv i).mono le_rfl (by norm_num))]
  simp_rw [run_read, ← combine z.pos]
  rw [h.display g hd z (a+a) _ hs,
    h.add z.good ha (by norm_num) (by norm_num) (by norm_num) u v hu hv]

theorem dynamo_const (x : S.Flag A) (hx : x.Bounded) :
    dynamo F p d A (fun _ => x) = F.board.play x := by
  obtain ⟨a,b,hx⟩ := hx
  let w := max (b-a) 1
  have hw : 0 < w := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨z⟩ := h.zoom g hd hw
  let u := write w a x
  have hu : u.InRange 0 1 := wr_range hw
    (by linarith [show b-a ≤ w from le_max_left _ _]) hx
  rw [show x = read w a u from (rw_back hw _ _).symm,
    h.display g hd z a (fun _ => u) (fun _ => hu),
    h.diag z.good u hu]
  simp [read,translate]

theorem normal : Normal F (Pool S p A) (dynamo F p d A) := by
  constructor
  · intro x hx t
    refine ⟨fun i => (hx i).addConst _,?_⟩
    obtain ⟨w,a,z,u,hu,rfl⟩ := h.single g hd x hx
    rw [h.display g hd z a u hu]
    simp_rw [read_shift]
    exact h.display g hd z _ u hu
  · intro x y hx hy i
    exact (hx i).inf (hy i)
  · intro x hx y hy e
    obtain ⟨w,a,z,u,v,hu,hv,rfl,rfl⟩ := h.pair g hd x hx y hy
    rw [h.display g hd z a u (fun i => (hu i).mono le_rfl (by norm_num)),
      h.display g hd z a v (fun i => (hv i).mono le_rfl (by norm_num))]
    refine read_le ((h.binary z.good).mono A (fun i => ?_))
    simpa only [wr_back z.pos] using write_le (w:=w) (a:=a) (e i)
  · intro x hx
    obtain ⟨w,a,z,u,hu,rfl⟩ := h.single g hd x hx
    have pe : p.paint F (fun i => read w a (u i)) = read w a (p.paint F u) := by
      unfold read
      rw [paint_shift h.slots,p.paint_scale h.slots]
    rw [pe, h.display g hd z a u hu]
    rw [← Score2.rk_eq, ← Score2.rk_eq]
    rw [rank_read _ h.slots.board_rank z.pos,
      rank_read _ ((h.slots.slot_rank L).mpr g.active.pos) z.pos,
      (h.binary z.good).rank hu,
      Score2.rk_eq, Score2.rk_eq,
      p.mean_paint h.slots,z.pixel.mean_paint h.slots]
    simp_rw [z.wt hd]

omit hd in
theorem activate (hb : 0 < b)
    (x : p.pane → S.Flag A) (hx : ∀ i, (x i).InRange (-b) b) :
    dynamo F p (2*b) A x = F.out b (F.ignition p b x) := by
  have pos := mul_pos zero_lt_two hb
  let u := fun i => write (2*b) (-b) (x i)
  rw [out, ← translate]
  apply h.entry g pos (Zoom.base g pos) (-b)
  refine ⟨u, fun i => wr_range pos (by linarith) (hx i),
    funext (fun i => (rw_back pos _ _).symm),?_⟩
  have e : u = fun i => fractional b (x i) := by
    funext i
    dsimp [u,write,fractional]
    rw [neg_neg]
  rw [e]
  rfl

omit hd in
theorem brake (hb : 0 < b) : Nonempty (F.Brake p b) := by
  have pos := mul_pos zero_lt_two hb
  obtain ⟨v,e,n⟩ := extend (fun _ => h.normal g pos) h.slots
  have c {A} (x : S.Flag A) : v A (fun _ => x) = F.board.play x :=
    e.const h.slots (h.dynamo_const g pos) x
  exact ⟨{
    apply := fun {A} => v A
    apply_eq := fun x hx =>
      (e.agree _ (fun i => (hx i).bounded)).trans (h.activate g hb x hx)
    budget := fun x => h.budget g (fun i => fractional b (x i))
    run := fun q => e.run q (h.dynamo_run g pos q)
    const := c
    add := fun ha => e.add _ _ (h.dynamo_add g pos ha)
    addConst := fun {A} _ t => ((n A).shift trivial t).2
    mono := fun {A} _ _ hx => (n A).mono trivial trivial hx
    mean := fun {A} _ => (n A).mean trivial
    call_le := fun {A} _ t => (n A).call_le h.slots trivial t trivial
      (by rw [c,Screen.play_constant])
    d1_le := fun {A} _ _ => (n A).d1_le h.slots trivial trivial
    dist_le := fun {A} _ _ => (n A).dist_le h.slots trivial trivial
  }⟩

end Laws

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.BrakeFluid

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface
open BrakeFluid

/-- Finite external depth additivity gives full table activation. -/
public theorem depthAPI : DepthAPI := by
  intro K S F h s d L a p r b hb
  exact Laws.brake ⟨h,s.toSlotLaw,s.toResponseLaw,d⟩ ⟨a,r⟩ hb

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface
