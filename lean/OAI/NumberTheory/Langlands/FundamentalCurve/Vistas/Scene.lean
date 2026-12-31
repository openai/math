module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Cube
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Leaf
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.ConduitTrace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.FrameAPI
import OAI.NumberTheory.Langlands.TensorPP.OfCategoryInterchange
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.Meter.MulBasic

/-!
# Tensor corners
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vistas

open scoped Ac
open Spec

variable {C : Ac} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
  {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {A B A' B' : C}

private theorem rect (m : Tape A X) (n : Tape B Y) (E F) :
    (m.cyl B).cell E ⊓ (n.lcyl A).cell F = (m.cell E).tensor (n.cell F) :=
  TensorPP.ofCategory_rect _ _ _



theorem On.tensor {i : Mor A A'} {j : Mor B B'} {m : Tape A' X} {n : Tape B' Y} {E F}
    (hi : On i m E) (hj : On j n F)
    {p : Tape (A' ⊗ₒ B') Z} {f g}
    (hf : p.Read (m.cyl B') f) (hg : p.Read (n.lcyl A') g) :
    On (i ⊗ₐ j) p (f ⁻¹' E ∩ g ⁻¹' F) where
  monic := hi.monic.tensor hj.monic
  meas := (hf.measurable hi.meas).inter (hg.measurable hj.meas)
  range := by
    rw [Mor.range_tensor, hi.range, hj.range, ← rect m n,
      hf.cell_eq hi.meas, hg.cell_eq hj.meas,
      p.cell_inter (hf.measurable hi.meas) (hg.measurable hj.meas)]

omit [Tensor C] [Measured C] [TensorMeasured C] in
private theorem sends {i : Mor A B} {s t} : i.Sends s t ↔ i.push s ≤ t := Mor.push_le_iff.symm

namespace Follows

private theorem left_cell (m : Tape A X) (E) :
    (m.cyl B).cell E = (m.cell E).tensor (⊤ : Sb B) := by
  rw [Sb.tensor_top]
  rfl

private theorem right_cell (m : Tape B X) (E) :
    (m.lcyl A).cell E = (⊤ : Sb A).tensor (m.cell E) := by
  rw [Sb.top_tensor]
  exact TensorPP.ofCategory_lcyl ..

theorem cyl {i : Mor A A'} {m : Tape A X} {n : Tape A' X}
    (h : Follows i m n) (j : Mor B B') :
    Follows (i ⊗ₐ j) (m.cyl B) (n.cyl B') := by
  intro E hE
  apply sends.mpr
  rw [left_cell, left_cell, Sb.push_tensor]
  exact Sb.tensor_mono (sends.mp (h E hE)) le_top


theorem lcyl {j : Mor B B'} {m : Tape B X} {n : Tape B' X}
    (h : Follows j m n) (i : Mor A A') :
    Follows (i ⊗ₐ j) (m.lcyl A) (n.lcyl A') := by
  intro E hE
  apply sends.mpr
  rw [right_cell, right_cell, Sb.push_tensor]
  exact Sb.tensor_mono le_top (sends.mp (h E hE))

theorem iso {i : Mor A A'} {j : Mor B B'} {m : Tape A X} {n : Tape A' X}
    (h : Follows i m n) {f : IsoA A B} {g : IsoA A' B'}
    (eq : f.hom ≫ₐ j = i ≫ₐ g.hom) :
    Follows j (m.iso f) (n.iso g) := by
  intro E hE
  apply sends.mpr
  change j.push (f.hom.push _) ≤ g.hom.push _
  rw [← Mor.seq_push, eq, Mor.seq_push]
  exact g.hom.push_mono (sends.mp (h E hE))

variable {D D' : C}

theorem cyl12 {m : Tape (A ⊗ₒ B) X} {n : Tape (A' ⊗ₒ B') X}
    {i : Mor A A'} {j : Mor B B'} (h : Follows (i ⊗ₐ j) m n) (k : Mor D D') :
    Follows (i ⊗ₐ (j ⊗ₐ k)) (m.cyl12 D) (n.cyl12 D') :=
  (h.cyl k).iso (by strings)


theorem cyl13 {m : Tape (A ⊗ₒ D) X} {n : Tape (A' ⊗ₒ D') X}
    {i : Mor A A'} {k : Mor D D'} (h : Follows (i ⊗ₐ k) m n) (j : Mor B B') :
    Follows (i ⊗ₐ (j ⊗ₐ k)) (m.cyl13 B) (n.cyl13 B') :=
  (h.cyl12 j).iso (by strings)

theorem edge24 {m : Tape (D ⊗ₒ D) X} {n : Tape (D' ⊗ₒ D') X}
    {k : Mor D D'} (h : Follows (k ⊗ₐ k) m n) (i : Mor A A') (j : Mor B B') :
    Follows ((i ⊗ₐ k) ⊗ₐ (j ⊗ₐ k)) (edge24 m A B) (edge24 n A' B') :=
  (h.lcyl (i ⊗ₐ j)).iso (by unfold tInterchange; strings)

end Follows
end OAI.NumberTheory.Langlands.FundamentalCurve.Vistas

end
end

/-!
# Scenes in a measured cube
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vistas

open Gram Spec ArithmeticIntersections Arith ED MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius

variable {E : Ac.{0}} [Tensor E] [Abel E] [Measured E] [TensorMeasured E]
    {S : Arith} {T : Trace S.G E}

theorem On.read_send {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {A : S.B} {B C : E} {a : T.Place A B} {i : Mor B C}
    {m : Label A Y} {n : Tape C X} {p : X → Y} {e}
    (h : On i n e) (hp : Measurable p) (s : Shows T a m i n p) :
    h.sub.Read (T.route.send a m) p := by
  have hs : Follows i (T.route.send a m) (n.map p hp) := by
    intro U hU
    rw [Meter.cell_map _ hU]
    exact s U hU
  exact h.read hs (n.read_map ..)

variable {G : Type} [Group G] [TopologicalSpace G] {q : TimeMode G} {d : ℕ} [NeZero d]
  {D : Data q.Mat} {B C : E} {Q : S.B}

structure Scene (g : Cube d D B) (T : Trace S.G E) (i : Mor C B) (b : T.Place Q C)
    (f : Frames d D) (r : Label (Q ⊗ₒ Q) (OrthoGroup d)) : Prop
    extends Seen g T i b f r where
  cube : g.Valid
  laws : Laws q.ρ d D
  frames : ValidFrames q.ρ f


namespace Scene

variable {g : Cube d D B} {i : Mor C B} {b : T.Place Q C}
  {f : Frames d D} {r : Label (Q ⊗ₒ Q) (OrthoGroup d)}
  (h : Scene g T i b f r)
  {B' : E} {k : Mor B' B} {e : Set (D.W (Fin d))}
  (hk : On k g.one e)

include h

include hk in
theorem pair : On (k ⊗ₐ i) g.two (pairEvent f e) :=
  hk.tensor h.good h.cube.l h.cube.r

theorem goodPair : On (i ⊗ₐ i) g.two (pairEvent f f.good) := h.pair h.good

theorem meas_R : Measurable f.R :=
  Rotation.measurable_iff.mpr h.frames.meas_R

theorem edgeRead :
    h.goodPair.sub.Read (T.route.send (T.route.pair b b) r) f.R :=
  h.goodPair.read_send h.meas_R h.edge

include hk in
theorem triple : On (k ⊗ₐ (i ⊗ₐ i)) g.three
    (D.pull .inl ⁻¹' e ∩ D.pull .inr ⁻¹' pairEvent f f.good) :=
  hk.tensor h.goodPair h.cube.tl h.cube.t23

include hk in
theorem quad : On ((k ⊗ₐ i) ⊗ₐ (i ⊗ₐ i)) g.four (quadEvent f e) :=
  (h.pair hk).tensor h.goodPair h.cube.fl h.cube.fr


theorem len_pos : 0 < len E C := by
  have hp : 0 < g.one.law f.good := h.cube.one ▸ h.frames.pos
  have hp' : 0 < g.one.measure f.good := by
    by_contra! hn
    have he := nonpos_iff_eq_zero.mp hn
    rw [Meter.law, Measure.smul_apply, he, smul_zero] at hp
    exact lt_irrefl _ hp
  have hx : 0 < h.good.sub.measure Set.univ := by
    rw [h.good.measure_sub, Measure.restrict_apply_univ]
    exact hp'
  rwa [Meter.measure_univ, Sb.rk_bot, Sb.rk_top, sub_zero, ENNReal.ofReal_pos] at hx

abbrev pairTape : Tape (B' ⊗ₒ C) (D.W (Two d)) := (h.pair hk).sub

theorem read12 :
    (h.triple hk).sub.Read ((h.pairTape hk).cyl12 C) (D.pull (e12 d)) :=
  (h.triple hk).read ((h.pair hk).follows.cyl12 i) h.cube.t12

theorem read13 :
    (h.triple hk).sub.Read ((h.pairTape hk).cyl13 C) (D.pull (e13 d)) :=
  (h.triple hk).read ((h.pair hk).follows.cyl13 i) h.cube.t13

theorem read23 :
    (h.triple hk).sub.Read ((T.route.send (T.route.pair b b) r).lcyl B') (f.R ∘ D.pull .inr) :=
  ((h.triple hk).read (h.goodPair.follows.lcyl k) h.cube.t23).trans
    (h.edgeRead.push _)


theorem cocycle :
    (WireSys.ofCategory E).IsCocycle C (T.route.send (T.route.pair b b) r) where
  pos := by simpa using h.len_pos
  triangle := by
    let W := WireSys.ofCategory E
    apply Meter.Read.hasMul
      ((h.read12 h.good).trans (h.edgeRead.push (W.rankCyl12 C))) (h.read23 h.good)
      ((h.read13 h.good).trans (h.edgeRead.push (W.rankCyl13 C)))
    rw [(h.triple h.good).measure_sub, ae_restrict_iff' (h.triple h.good).meas,
      ← Meter.ae_law, h.cube.three]
    filter_upwards [h.frames.cocycle] with w hw
    intro he
    exact hw he.1 he.2

theorem pairLaw_eq : (h.pairTape hk).law = pairLaw f e := by
  rw [pairTape, On.law_sub, h.cube.two]
  rfl

theorem quadLaw_eq : (h.quad hk).sub.law = quadLaw f e := by
  rw [On.law_sub, h.cube.four]
  rfl


theorem readL :
    (h.quad hk).sub.Read ((h.pairTape hk).cyl (C ⊗ₒ C)) (D.pull .inl) :=
  (h.quad hk).read ((h.pair hk).follows.cyl _) h.cube.fl

theorem readR :
    (h.quad hk).sub.Read ((h.pairTape h.good).lcyl (B' ⊗ₒ C)) (D.pull .inr) :=
  (h.quad hk).read (h.goodPair.follows.lcyl _) h.cube.fr

theorem read24 :
    (h.quad hk).sub.Read (edge24 (T.route.send (T.route.pair b b) r) B' C)
      (f.R ∘ D.pull (e24 d)) :=
  ((h.quad hk).read (h.goodPair.follows.edge24 k i) h.cube.f24).trans
    ((h.edgeRead.push _).push _)

theorem meas_yref : Measurable (yref f) := by
  have hh : Continuous (fun y : BasisLabel d q.Mat => fun j => y j 1) := by fun_prop
  exact hh.measurable.comp h.frames.meas_Y

end Scene
end OAI.NumberTheory.Langlands.FundamentalCurve.Vistas

end
end

/-!
# Soundness of the leaf prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vistas

open Gram Spec ArithmeticIntersections Arith ED MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius

variable {E : Ac.{0}} [Tensor E] [Abel E] [Measured E] [TensorMeasured E]
    {S : Arith} {T : Trace S.G E}
variable {G : Type} [Group G] [TopologicalSpace G] {q : TimeMode G} {d : ℕ} [NeZero d]
  {D : Data q.Mat} {B C : E} {Q : S.B}

variable {g : Cube d D B} {i : Mor C B} {b : T.Place Q C}
  {f : Frames d D} {r : Label (Q ⊗ₒ Q) (OrthoGroup d)}
  (h : Scene g T i b f r)
  {B' : E} {k : Mor B' B} {e : Set (D.W (Fin d))}

local instance [S.Full] (A : S.B) : RankCC ((Spec.wires S).pred A) :=
  inferInstanceAs (RankCC (Sb (S.gen A)))

include h in
theorem Scene.edgeValid [S.Full] : Edge r where
  neutral := h.neutral
  cocycle := (T.route.cocycle b r).mp h.cocycle
  clear := h.clear


theorem brank_place {X : S.B} (a : T.Place X B) : brank X = len E B := by
  rw [← WireSys.mass_ofCategory]
  exact (Sb.rk_top _).symm.trans (T.route.mass a)

include h in
theorem Scene.pos : 0 < brank Q := brank_place b ▸ h.len_pos

variable [Division] {J Y : Type} [Fintype J] [MeasurableSpace Y]
  {y : D.W (Two d) → Y} {s : Scalar S}
  {A : FramedList Q J Y} {a : T.Place (A.A 0) B'}
  (L : Leaf g s T i b e k y A a) (hy : Measurable y)
  {F : Ref Q d} {c : T.Place (F.A 0) C}
  (LF : Leaf g s T i b f.good i (yref f) F c)

namespace Scene

include h L hy

theorem leafRead :
    (h.pairTape L.corner).Read (T.route.send (T.route.pair a b) A.m) y :=
  (h.pair L.corner).read_send hy L.shows

theorem leafLaw : A.m.law = (pairLaw f e).map y := by
  rw [← T.route.send_law (T.route.pair a b) A.m,
    (h.leafRead L hy).law_eq, h.pairLaw_eq L.corner]

theorem leafValid : A.Valid s r where
  horizontal := L.horiz
  paints := L.paints
  comm := (T.route.edgeComm a b A.m r).mp <|
    (((h.read12 L.corner).trans ((h.leafRead L hy).push _)).joint
      (h.read23 L.corner)).commute

variable [S.Full]

omit hy in
theorem leafNeutral : Bundle.Neutral (A.full 0) :=
  L.neutral.tensor h.neutral


variable [StandardBorelSpace Y]
include LF

theorem weaveRead :
    (h.quad L.corner).sub.Read
      (T.route.send (T.route.pair (T.route.pair a b) (T.route.pair c b))
        (A.weave F r)) (window f y) := by
  unfold FramedList.weave weaveRaw window
  apply T.route.read_prod
  · apply T.route.read_prod
    · rw [T.route.send_cyl]
      exact (h.readL L.corner).trans ((h.leafRead L hy).push _)
    · rw [T.route.send_lcyl]
      exact (h.readR L.corner).trans ((h.leafRead LF h.meas_yref).push _)
  · rw [T.route.send_edge24]
    exact h.read24 L.corner

theorem weaveLaw : (A.weave F r).law = (quadLaw f e).map (window f y) := by
  rw [← T.route.send_law (T.route.pair (T.route.pair a b) (T.route.pair c b)),
    (h.weaveRead L hy LF).law_eq, h.quadLaw_eq L.corner]


end Scene

omit [Division] in
theorem send_pre {X X' : S.B} (t : T.Place X B) (j : IsoA X' X)
    (m : Label X Y) :
    T.route.send (T.pre t j) (m.iso j.symm) = T.route.send t m := by
  have hj : T.route.ok (T.pre t j) t j (.refl B) :=
    (Mor.seq_aid _).symm
  rw [T.route.send_iso (T.route.symm hj)]
  apply Meter.ext
  intro V hV
  exact (WireSys.ofCategory E).map_aid _

namespace Scene

variable [S.Full] [StandardBorelSpace Y] [Spec.FrameAPI]
include h hy LF

theorem price {t row}
    (hs : s.Valid)
    (ha : Paired g s T i b f F c e k y A a t row)
    (x : J ⊕ Fin d → ℤ) (U) (hU : MeasurableSet U) :
    (A.crossPrice s F r (fun j => (x j : ℂ)) (fun j => (x j : ℂ)) U).re =
      ∫ w in window f y ⁻¹' U,
        fee4 D t (row (x ∘ Sum.inl)) (x ∘ Sum.inr) w ∂quadLaw f e := by
  obtain ⟨X, p, m, hX, hm, hp⟩ := ha.quad
  have hw := h.weaveRead ha.toLeaf hy LF
  have he : m = (A.weave F r).iso (baseSplit p).symm := by
    apply T.route.send_injective (T.pre _ (baseSplit p))
    rw [send_pre]
    exact ((h.quad ha.corner).read_send hw.measurable hm).eq hw .rfl
  have hv := Spec.FrameAPI.pair hs h.edgeValid
    (h.leafValid ha.toLeaf hy) (h.leafValid LF h.meas_yref)
  rw [(hv.split hX p).price _ _ _ hU, ← he]
  exact hp x U hU

end Scene
end OAI.NumberTheory.Langlands.FundamentalCurve.Vistas
