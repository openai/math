module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.StampOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.WovenMap
public import OAI.NumberTheory.Langlands.WireSys.Triple
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.ImageCylinder
import OAI.NumberTheory.Langlands.TensorPP.TripleWhisker
import OAI.NumberTheory.Langlands.RankHomLimit

/-!
# Stamping cylinders and moving along isomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r : Reed A) {X : B.R.N}

open Filter hiding map_sup map_inf
open scoped _root_.Topology

section

variable {Y : B.R.N}
variable (j : (duo T).pred X → (duo T).pred Y)
variable (g : ∀ w, RankHom ((duo T).pred (A.tapeWire w ⊗ₒ X))
  ((duo T).pred (A.tapeWire w ⊗ₒ Y)))
variable (him : ∀ {p : Profile T.K} {w : NNReal}, p.mass ≤ w →
  ∀ d, r.image w p (j d) = g w (r.image w p d))
include him

private theorem eventually_pattern_map (s : Motif T X) :
    ∀ᶠ w in atTop, r.pattern w (s.map id j) = g w (r.pattern w s) := by
  induction s with
  | red p d =>
    filter_upwards [eventually_ge_atTop p.mass.toNNReal] with w h
    exact him (Real.toNNReal_le_iff_le_coe.mp h) d
  | join _ _ h k =>
    filter_upwards [h, k] with w h k
    rw [Stencil.map, pattern_join, pattern_join, map_sup, h, k]
  | meet _ _ h k =>
    filter_upwards [h, k] with w h k
    rw [Stencil.map, pattern_meet, pattern_meet, map_inf, h, k]

variable [r.M.R.IsDense] [r.M.R.FormComplete] [r.Stamped]

private theorem stamp_map
    (hrad : ∀ (w v) (i) (d), g w ((duo T).pre (A.rad i w.prop v.prop ▷ₐ X) d) =
      (duo T).pre (A.rad i w.prop v.prop ▷ₐ Y) (g v d))
    (f : r.Pan X → r.Pan Y) (hf : Continuous f)
    (h : ∀ s, r.pan (s.map id j) = f (r.pan s))
    (w : NNReal) {x : r.Pan X} (hx : r.Woven x) :
    r.stamp w (f x) = g w (r.stamp w x) := by
  obtain ⟨s,a⟩ := hx.approx
  have b : Tendsto (fun n => r.pan ((s n).map id j)) atTop (𝓝 (f x)) := by
    simp only [h]
    exact (hf.tendsto x).comp a
  apply tendsto_nhds_unique (r.tendsto_stamp w b (.of_forall fun n => r.woven_pan _))
  refine (((g w).continuous.tendsto _).comp
    (r.tendsto_stamp w a (.of_forall fun n => r.woven_pan _))).congr' (.of_forall fun n => ?_)
  change g w (r.stamp w _) = r.stamp w _
  obtain ⟨v,hw,e₁,e₂,e₃⟩ := ((eventually_ge_atTop w).and
    ((r.eventually_stamp_pan (s n)).and
      ((r.eventually_stamp_pan ((s n).map id j)).and (r.eventually_pattern_map j g him (s n))))).exists
  let i := Classical.arbitrary Nat.Primes
  rw [← r.stamped.rad hw i (r.woven_pan (s n)), ← r.stamped.rad hw i (r.woven_pan ((s n).map id j)),
    hrad, e₁, e₂, e₃]

end

variable [r.M.R.IsDense] [r.M.R.FormComplete] [r.Stamped]
variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

theorem stamp_cyl (w : NNReal) {x : r.Pan X} (hx : r.Woven x) (Y : B.R.N) :
    r.stamp w (r.M.tenPan x ⊤) = (duo T).ten.cyl12 Y (r.stamp w x) :=
  r.stamp_map ((duo T).ten.cyl Y) (fun _ => (duo T).rankCyl12 Y)
    (fun h d => r.image_cyl h d Y) (fun _ _ _ _ => (duo T).ten.cyl12_pre_wr ..)
    _ (r.M.tenPan_right X _).continuous (fun s => r.pan_cyl s Y) w hx

theorem stamp_lcyl (w : NNReal) (Y : B.R.N) {x : r.Pan X} (hx : r.Woven x) :
    r.stamp w (r.M.tenPan ⊤ x) = (duo T).ten.cyl13 Y (r.stamp w x) :=
  r.stamp_map ((duo T).ten.lcyl Y) (fun _ => (duo T).rankCyl13 Y)
    (fun h d => r.image_lcyl h Y d) (fun _ _ _ _ => (duo T).ten.cyl13_pre_wr ..)
    _ (r.M.tenPan_left _ X).continuous (r.pan_lcyl Y) w hx

theorem stamp_iso (w : NNReal) {Y : B.R.N} (e : IsoA X Y) {x : r.Pan X} (hx : r.Woven x) :
    r.stamp w (r.M.panIso e x) = (duo T).map (A.tapeWire w ◁ₐ e.hom) (r.stamp w x) := by
  refine r.stamp_map ((duo T).map e.hom)
    (fun v => (duo T).rankIso ((tLeft (A.tapeWire v)).iso e))
    (fun h d => r.image_iso h e d) ?_ _ (r.M.continuous_panIso e) (r.pan_iso e) w hx
  intro u v i d
  rw [(duo T).rankIso_apply, (duo T).rankIso_apply, (duo T).map_hom, (duo T).map_hom,
    ← (duo T).pre_seq, ← (duo T).pre_seq]
  let f := A.rad i u.prop v.prop
  have k : A.tapeWire u ◁ₐ e.inv ≫ₐ f ▷ₐ X = f ▷ₐ Y ≫ₐ A.tapeWire v ◁ₐ e.inv := by
    rw [wl_seq_wr, wr_seq_wl]
  exact congrArg (fun a => (duo T).pre a d) k

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
