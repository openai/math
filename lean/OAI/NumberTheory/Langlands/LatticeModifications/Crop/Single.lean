module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Stunt
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Woven
import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Ladder
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.BLine.HarmMax
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Single coupon: weaving a sliced show
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open CategoryTheory.Langlands

open ArithmeticIntersections.Reel BLine FB

def tariff (m : Micro) (s c : ℝ) : Quote :=
  ⟨premium m s, m.leafTail s, c, allowance m, due m s 1 / premium m s⟩

variable {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
  {P : Pool}

section

open Rack Theater
variable {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C} {A : Row C}

private lemma cropping {v : Season Ω S P} {m : Micro} {s : ℝ} (w : ℝ) (hw : 0 < w)
    {o : P.X → S A} (ot : ∀ i, Tint v i o)
    (bd : ∃ d, ∀ x, Between (o x) d)
    (f : P.X → Slice (S A))
    (u : Tint v .pos (fun x => (f x).u))
    (n : Tint v .neg (fun x => (f x).v))
    {T x} (a : v.arc T x) :
    let y z := (f (x z)).showAt m s (w*P.H (x z)) (o (x z))
    T.Crop (fun z => (y z).display) (fun z => premium m s * (y z).fee) := by
  let h := v.data a
  have p := u.signed a
  have r := (n.signed a).inf ((ot _).signed a)
  have g := ((h.height.const_mul w).const_mul 2).neg
  have b := ((ot .pos).signed a).shift g
  refine ⟨⟨(p.reg.inf r.reg).sup b.reg, ?_⟩, fun z _ hz => ?_,
    Theater.charge h.valid.isOpen p r b (fun _ _ => ⟨rfl,mul_div_cancel₀ _ (premium_pos ..).ne'⟩)⟩
  · obtain ⟨d,k⟩ := bd
    intro y hy
    refine ⟨d + 2*(w*P.top), ?_⟩
    have hh : ∀ᶠ z in y.cn, pt z ∈ T.U :=
      Filter.mem_comap.mpr ⟨_,h.valid.isOpen.mem_nhds hy, Set.Subset.rfl⟩
    filter_upwards [hh] with z hz
    have hp := P.pos (h.active hz)
    have top := P.top_pos
    constructor
    · apply le_sup_of_le_right
      rw [neg_add, ← BT.shift_shift]
      exact BT.shift_mono (k _).1 (by gcongr; exact P.bound (h.active hz))
    · apply le_trans _ (le_trans (k (x z)).2 (shift_mono_right _ (by simp; positivity)))
      exact sup_le (inf_le_of_right_le inf_le_right) (shift_le _ (by simp; positivity))
  · change ∀ᶠ t in nhds z, (f (x t)).u ⊓ _ ⊔ _ = (f (x z)).u ⊓ _ ⊔ _
    filter_upwards [u.still a z hz,n.still a z hz,(ot .pos).still a z hz,harm_still T g z hz]
      with t h1 h2 h3 h4
    rw [h1,h2,h3,h4]

end

section
open scoped Ac

variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable {A : Row (FB C)} {v : Season Ω (system C) P}
  {m : Micro} {w s c : ℝ} {f : P.X → ℝ} {d : P.Token → Cut A}

private lemma slice_show (hw : 0 < w) (hc : 0 ≤ c)
    (absf : ∀ x, P.active x → |f x| ≤ c * P.H x)
    (sold : ∀ x k, P.admits x k → sale A (d k) = m.leafTail s)
    (flin : ∀ x, P.path x → Linear (f ∘ x))
    (z : Pad (system C)) (u : P.X → Slice (system C (A * z.row)))
    (hu : Tint v .pos (fun x => (u x).u))
    (hv : Tint v .neg (fun x => (u x).v))
    (tiny : ∀ t x y, P.tiny t x y → Slice.Tiny m (P.H x) t (u x) (u y))
    (hwgt : ∀ x, (u x).d = c * P.H x + f x)
    (hs : ∀ x k, P.admits x k →
      Slice.Valid m s (P.H x) (w*P.H x) (2*(c*P.H x)) (seat A z P (P.H x))
        (plated A z P (P.H x) (4*(w*P.H x)) (d k)) (u x)) :
    Woven v w A (tariff m s c) f d := by
  let := BTMetric.rankCC (system C (A*z.row))
  have g : (tariff m s c).Good := by
    obtain ⟨x,k,hx⟩ := P.exists_pair
    exact ⟨m.leafTail_pos s,(le_add_of_nonneg_right (by positivity)).trans
      (hs x k hx).regime.rate_ok,hc,(allowance_pos _).le⟩
  let raw x := (u x).showAt m s (w*P.H x) (seat A z P (P.H x))
  have thi x (hx : P.active x) :
      Thin (w*P.H x) (premium m s) (seat A z P (P.H x)) (raw x).display := by
    obtain ⟨k,hx⟩ := hx
    exact (hs x k hx).thin
  have eq x : lowered (tariff m s c) f raw x =
      (u x).corrected m s (w*P.H x) (seat A z P (P.H x)) := by rw [Slice.corrected,hwgt]; rfl
  refine ⟨z,raw,{
    toGood := g
    width := hw
    correction := fun e => absf _ e
    same := ?_
    thin := thi _
    target_thin := fun e => aim_thin hw g (P.pos ⟨_,e⟩) (sold _ _ e) _
    hit := ?_
    move := ?_
    performs := ?_
    sold := fun e => sold _ _ e
  }⟩
  · intro x y hxy
    unfold raw Slice.showAt
    rw [hu.same hxy,hv.same hxy,(P.same_level hxy).2.2]
  · intro x k hx
    rw [eq,aim,tariff]
    have e := (hs x k hx).close
    rw [Slice.ideal,due_linear,mul_div_right_comm] at e
    exact e
  · intro t x y hxy
    rw [eq,eq,hxy.level.2.2]
    cases hxy with
    | tiny e =>
      obtain ⟨⟨_,a⟩,⟨_,b⟩,h⟩ := P.tiny_level e
      have eb := hs _ _ b
      rw [h] at eb
      exact Slice.Tiny.close (hs _ _ a) eb (tiny _ _ _ e) (P.tiny_range e)
    | @path r e ht =>
      obtain ⟨k,a⟩ := P.path_token e
      have lin : Slice.Affine (fun t => u (r t)) := by
        refine ⟨hu.bends e,hv.bends e,fun h => ?_⟩
        rw [hwgt,hwgt,hwgt,P.path_level e _ h.left,P.path_level e _ h.right,
          P.path_level e _ h.center]
        have eqn := (flin _ e).chord h
        simp only [Function.comp_apply] at eqn
        linear_combination eqn
      have all := fun t ht =>
        (P.path_level e t ht ▸ hs _ _ (a t ht))
      exact lin.close all ht
  · intro T x a _ t ht
    refine Performs.crop (v.data a).filmed (thi _ ((v.data a).active ht)).le
      (cropping _ hw (o := fun x => seat A z P (P.H x)) ?_ ?_ _ hu hv a)
    · intro s
      exact (tint_H _ (fun _ => (0 : system C A)) (fun _ _ _ => .const _)).mul z.tint
    · obtain ⟨b,h⟩ := z.bounded
      refine ⟨b,fun x => ?_⟩
      unfold Theater.Between seat
      rw [← (system C).mul_zero_zero A z.row,← LMS.mul_shift,← LMS.mul_shift]
      exact ⟨(system C).mul_mono le_rfl (h P _).1,(system C).mul_mono le_rfl (h P _).2⟩

open EN

variable [VelocityKit.{0}] [KnifeAPI] [StuntAPI]
    {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}

/-- Woven show of one job. -/
theorem Singer.single (q : Singer R p C) {L : Lab K}
    {b : P.Token → RayBeam (State q.geo L)}
    (h : Assay m (q.ink v) b f)
    (g : ∀ x, P.active x → Regime m s (P.H x) (w * P.H x))
    (hw : 0 < w) (hc : 0 ≤ c)
    (absf : ∀ x, P.active x → |f x| ≤ c * P.H x) :
    Woven v w (q.row L) (tariff m s c) f
      (fun k => (q.vocal.score (b k).dir).ge (strike m s)) := by
  have hm : Massive m := let ⟨_,hx⟩ := P.exists_pair; (g _ hx).massive
  obtain ⟨b₀,y,n,⟨_,dy⟩,⟨_,dn⟩,read⟩ := h.pair
  obtain ⟨z,u,v',hu,hv⟩ := Doubled.both (StuntAPI.doubled q .pos hm dy)
    (StuntAPI.doubled q .neg hm dn)
  let lo t := -(strike m s * late m t + (b₀+c*t))
  let hi t := -(strike m s * early m t + (b₀+c*t))
  refine slice_show hw hc absf (fun x k e => q.price_tag (h.variance e) _) (fun _ => h.linear)
    z (fun x => ⟨shift (u x) (lo (P.H x)), shift (v' x) (hi (P.H x)), c*P.H x + f x⟩)
    (hu.toTint.shiftH lo ?_) (hv.toTint.shiftH hi ?_) ?_ (fun _ => rfl) ?_
  · intro T x a
    have e := (v.data a).height
    exact (((e.const_mul _).const_mul _).add ((harmOn_const _).add (e.const_mul _))).neg
  · intro T x a
    have e := (v.data a).height
    unfold hi early
    simp only [div_eq_inv_mul]
    exact ((((e.const_mul _).const_mul _).const_mul _).add
      ((harmOn_const _).add (e.const_mul _))).neg
  · intro t x y e
    rw [(P.tiny_level e).2.2]
    exact ⟨(hu.tiny e).move _,(hv.tiny e).move _, by simpa using h.tiny e⟩
  · intro x k e
    have a : P.active x := ⟨_,e⟩
    have hx := P.pos a
    have lad := (q.ladder (h.variance e) hx
      (show 0 ≤ 4 * (w * P.H x) from by positivity)).pad (z.point P (P.H x))
    refine ⟨g x a, ?_, lad.coupon _, ?_⟩
    · have k := abs_le.mp (absf x a)
      constructor <;> dsimp <;> linarith only [k]
    · let := BTMetric.rankCC (system C (q.row L * z.row))
      rw [← q.sing₀ L] at lad
      have sp := KnifeAPI.cut (g x a) (q.panel.pad _) lad
        (read x k e) (hu.near a) (hv.near a)
      rw [q.sing₀] at sp
      dsimp
      rw [BT.shift_shift,BT.shift_shift]
      unfold report at sp
      unfold lo hi
      ring_nf at sp ⊢
      exact sp

end

variable {ι : Type}

def Quote.combine (s : Finset ι) (q : ι → Quote) : Quote where
  r := ∏ i ∈ s, (q i).r
  p := ∏ i ∈ s, (q i).p
  c := ∑ i ∈ s, (q i).c
  e := ∑ i ∈ s, (q i).e
  b := ∑ i ∈ s, (q i).b

lemma Quote.combine_empty (q : ι → Quote) : Quote.combine ∅ q = Quote.unit := by
  simp [combine,unit]

lemma Quote.combine_cons (q : ι → Quote) (i) {s : Finset ι} (h : i ∉ s) :
    Quote.combine (s.cons i h) q = (q i).times (Quote.combine s q) := by
  simp [combine,times]

open EN Lab Rack FB
open scoped Ac

variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

theorem Singer.collect [Fintype ι] (q : Singer R p C) {L : Lab K} {A : ι → Lab K}
    {v : Season Ω (system C) P} {w : ℝ} (hw : 0 < w)
    (hc : (system C).Convolution)
    (r : Parts L A) (Q : ι → Quote) (f : ι → P.X → ℝ) (D : ∀ i, P.Token → Cut (q.row (A i)))
    (h : ∀ i, Woven v w _ (Q i) (f i) (D i)) :
    Woven v w (q.row L) (Quote.combine Finset.univ Q) (∑ i, f i)
      (fun k => q.rep.fiber.sub.weave r (fun i => D i k)) := by
  let := q.valid.scalar
  suffices g : ∀ s B a (x : Weaver.Plan A s B a),
      Woven v w (q.row B) (Quote.combine s Q) (∑ i ∈ s, f i)
        (fun k => q.rep.fiber.sub.run (fun i => D i k) x) from g _ _ _ _
  intro s B a x
  induction x with
  | nil =>
      simp only [Quote.combine_empty, Finset.sum_empty, Weaver.run, KitRep.sub_unit]
      exact Woven.unit hw _
  | cons i _ _ ih =>
      simp only [Quote.combine_cons, Finset.sum_cons, Weaver.run, KitRep.sub_mul,
        KitRep.fiber_tensIso]
      exact (Woven.mul hc (h i) ih).parallel (q.tandem ..)
  | via e _ ih =>
      simp only [Weaver.run,KitRep.sub_act, KitRep.fiber_gate]
      exact ih.parallel (q.relay e)

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
