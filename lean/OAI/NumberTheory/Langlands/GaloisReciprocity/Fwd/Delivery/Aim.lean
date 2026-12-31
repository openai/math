module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.ExactAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.Routes
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.Box
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Stencils
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.Long
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Emitter
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Trials.Force
import OAI.NumberTheory.Langlands.Biscore.BiscoreOps

/-!
# Marker strips

Aiming at Gaussian frames. Since targets everywhere head toward a determinate
limit, it is enough to have frames on each finite set.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery

open Combinatorics.Langlands

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} [R.Full] {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
    {U : Set Nat.Primes} {B : Box L} {w : ℝ} {p : Nat.Primes} {a b : ℝ}

open Samples ProbabilityTheory
open scoped ComplexConjugate InnerProductSpace

variable {K : Packet} {k : Kit t}

/-- Validity context for delivery. -/
structure On (K : Packet) (k : Kit t) : Prop where
  tape : t.Valid
  mult : t.mult = 1
  pkt : K.Valid
  kit : k.Valid K

section
variable {A M : Type} [CompleteLattice A] [Ranked A] [CutOK A]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M]

/-- Markers as limits. -/
def Kit.strip (k : Kit t) (read : Icon t → Score2 A) : Strip A := fun i b =>
  limUnder atTop fun r : ℝ =>
    (read (k.icons i b r false)).scale r + (read (k.icons i b r true)).scale r

theorem Targets.realizes {read : Icon t → Score2 A} {s} {F : TimeFrame A M s} {v}
    (h : Targets k read F v) :
    F.Realizes (k.strip read) v := by
  intro i hi b
  refine Tendsto.limUnder_eq (tendsto_iff_dist_tendsto_zero.mpr ?_)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [dist_comm]
  exact h i hi b r hr

/-- Each marker is both realized in frames and aimed at quantitatively. -/
structure Hits (k : Kit t) (read : Icon t → Score2 A) {M : Type} [NormedAddCommGroup M]
    [InnerProductSpace ℂ M] (v : M) : Prop where
  mass : rk (⊤ : A) = 1
  norm : ⟪v, v⟫_ℂ = 1
  aim : ∀ s, ∃ F : TimeFrame A M s, Targets k read F v

namespace Hits
variable {read : Icon t → Score2 A} {v : M} (h : Hits k read v)
include h

theorem frames (s) : ∃ F : TimeFrame A M s, F.Realizes (k.strip read) v := by
  obtain ⟨F,hF⟩ := h.aim s
  exact ⟨_, hF.realizes⟩

theorem standard : Standard (k.strip read) :=
  standard_of_realized h.frames h.norm

theorem law (i b) : (k.strip read i b).law = gaussianReal 0 2 := by
  obtain ⟨F,hF⟩ := h.frames {i.1}
  have hv : (k.strip read i b).npair (k.strip read i b) = 2 := by
    rw [h.standard.gram]
    cases b <;> norm_num [sign]
  rw [hF i (by simp)] at hv ⊢
  have e := F.law v (((sign b : ℂ) * conj (phase i.2)) • F.basis i.1)
  simpa only [hv, Score.nlaw, h.mass, inv_one, ENNReal.ofReal_one, one_smul,
    Real.toNNReal_ofNat] using e

theorem estimate (i b) {r : ℝ} (hr : 0 < r) :
    dist ((read (k.icons i b r false)).scale r + (read (k.icons i b r true)).scale r)
      (k.strip read i b) ≤ 2/r := by
  obtain ⟨F,hF⟩ := h.aim {i.1}
  rw [dist_comm, hF.realizes i (by simp)]
  exact hF i (by simp) b r hr

end Hits
end

abbrev day (t : ETape P L) (w : ℝ) (B : Box L) :=
  fun x : Icon t => x.dry w B

abbrev night (t : ETape P L) (w : ℝ) (B : Box L) (p a b) (j : ℤ) :=
  fun x : Icon t => x.wet w B p a b j

/-- One marker, everywhere. -/
def Kit.marker (k : Kit t) (i : ℕ × Bool) (c : Bool) : Icon t where
  dry w B := k.strip (day t w B) i c
  wet w B p a b j := k.strip (night t w B p a b j) i c

namespace On

variable (h : On K k)
include h

lemma dry_rk (hb : B.mass < w) : rk (box t w B) = B.mass := by
  rw [rk_box h.tape hb, h.mult, one_mul]

lemma wet_rk (hb : B.mass < w) (p) (hab : a < b) :
    rk (P.sp p a b (t.T w) (box t w B)) = (b-a)*B.mass := by
  rw [rk_wet_box h.tape hb p hab.le, h.mult, one_mul]

theorem dry (hb : B.mass < w) : Hits k (day t w B) (1 : ℂ) where
  mass := RankUnit.rk_top (by rw [h.dry_rk hb]; exact B.mass_pos.ne')
  norm := by simp
  aim := h.kit.dry w B hb

theorem wet (hb : B.mass < w) (hp : p ∈ K.sig.good) (hab : a < b) (j) :
    Hits k (night t w B p a b j) (K.v p j) where
  mass := RankUnit.rk_top (by
    rw [h.wet_rk hb p hab]; exact (mul_pos (sub_pos.mpr hab) B.mass_pos).ne')
  norm := by rw [h.pkt.gram hp, sub_self, h.pkt.sigValid.zero _ hp]
  aim s := by
    obtain ⟨F,hF⟩ := h.kit.wet w B p a b hb hp hab s
    exact ⟨F,hF j⟩

end On

/-!
## Approval of marker levels

Estimate all marker levels simultaneously by **one finite lattice expression**
(using a prepared stencil at one radius) in travelling, billed icon levels.
-/

private abbrev Mesh := Finset (ℝ × ℝ)

section
variable {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]

private def tile (S : Mesh) (r : ℝ) (x y : Score2 A) : A :=
  Stencil.read S (x.scale r).ge (y.scale r).ge

private def bound (r : ℝ) :=
  √(r * (r * ∫ x : ℝ, x^2 ∂gaussianReal 0 1))

private lemma dist_bound {r : ℝ} (hr : 0 < r) {x : Score2 A}
    (hx : x.law = gaussianReal 0 1) : dist (x.scale r) 0 ≤ bound r := by
  unfold bound
  rw [← hx, ← Score.pair_self_eq_integral, ← Score.pair_scale _ _ hr.le,
    ← Score.scale_pair _ _ hr.le, ← Score.d2_zero_sq]
  exact (Real.sqrt_sq (dist_nonneg (x := x.scale r) (y := 0))).ge

private lemma tile_insert (S : Mesh) (z) {r : ℝ} (hr : 0 < r) (x y : Score2 A) :
    tile (insert z S) r x y = (x.ge (z.1/r) ⊓ y.ge (z.2/r)) ⊔ tile S r x y := by
  rw [tile, Stencil.read, Finset.sup_insert, Score2.toScore_scale, Score2.toScore_scale,
    Score.ge_scale _ hr, Score.ge_scale _ hr]
  rfl

end

private def paint (S : Mesh) (r : ℝ) (x y : Icon t) : Levels t where
  dry w B := (tile S r (x.dry w B) (y.dry w B)).val
  wet w B p a b j := (tile S r (x.wet w B p a b j) (y.wet w B p a b j)).val

omit [R.Full] in
private lemma levels_ext {x y : Levels t} (h : x.dry = y.dry) (i : x.wet = y.wet) :
    x = y := by cases x; cases y; congr

private lemma paint_ok (h : t.Valid) {f : Ferry t} (hf : f.Valid U) (S : Mesh) {r : ℝ}
    (hr : 0 < r) {x y : Icon t} (hx : x.Valid U f) (hy : y.Valid U f) :
    Approved U f (paint S r x y) := by
  induction S using Finset.induction_on with
  | empty => exact Approved.bot hf h
  | @insert z S _ ih =>
    have a := (hx.approved (z.1/r)).combine (hy.approved (z.2/r)) hf h false
    refine Eq.mpr (congrArg _ ?_) (a.combine ih hf h true)
    apply levels_ext
    · funext w B; simp only [paint, tile_insert _ _ hr]; rfl
    · funext w B p a b j; simp only [paint, tile_insert _ _ hr]; rfl

private lemma dist_lift {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]
    {x : A} {u v : RankUnit x} {m ε : ℝ} (hm : rk x = m) (h : rdist u v < ε) :
    rdist u.val v.val ≤ ε * m := by
  rw [RankUnit.rdist_val, ← hm, mul_comm ε]
  exact mul_le_mul_of_nonneg_left h.le (rk_nonneg x)

theorem On.approved (h : On K k) (i c s) :
    Approved K.sig.good k.ferry ((k.marker i c).ge s) := by
  refine Approved.closed h.kit.ferry fun ε he => ?_
  have : NullSingletonClass (gaussianReal 0 2) := nullSingletonClass_gaussianReal (by norm_num)
  obtain ⟨δ,hd,hs⟩ := Stencil.exists_stencil.{0} (gaussianReal 0 2) s he
  let r := 2 / δ
  have hr : 0 < r := by unfold r; positivity
  have hr' : 2 / r ≤ δ := by rw [div_le_iff₀ hr, mul_div_cancel₀ _ hd.ne']
  obtain ⟨S,hS⟩ := hs (bound r)
  have hx := h.kit.icons i c r false hr
  have hy := h.kit.icons i c r true hr
  refine ⟨_, paint_ok h.tape h.kit.ferry S hr hx hy, ?_, ?_⟩
  · intro w B hb
    have g := h.dry hb
    exact dist_lift (h.dry_rk hb)
      (hS (dist_bound hr (hx.twin.dry w B hb)) (dist_bound hr (hy.twin.dry w B hb))
        (g.law i c) ((g.estimate i c hr).trans hr'))

  · intro w B p a b hb hp hab j
    have g := h.wet hb hp hab j
    exact dist_lift (h.wet_rk hb p hab)
      (hS (dist_bound hr (hx.wet w B p a b j hb hp hab))
        (dist_bound hr (hy.wet w B p a b j hb hp hab)) (g.law i c)
        ((g.estimate i c hr).trans hr'))

/-!
## Transport

Marker levels slide, as do their complements. Consequently:
* exact agreement across narrow or wide windows with specialized generic levels;
* lens inclusion (also of top slot);
* exact agreement under projection of widths.
-/

section

variable {D M : Type} [CompleteLattice D] [Ranked D] [CutOK D]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] {v : M}

lemma Hits.compl {read : Icon t → Score2 D} (h : Hits k read v) (i c s) :
    IsCompl ((k.strip read i c).ge s) ((k.strip read i (!c)).ge (-s)) := by
  suffices a : ∀ r, IsCompl ((k.strip read i false).ge r) ((k.strip read i true).ge (-r)) by
    cases c
    · exact a s
    · simpa using (a (-s)).symm
  intro r
  have e : (k.strip read i true).gt (-r) = (k.strip read i true).ge (-r) := by
    apply eq_of_le_of_rk_ge (Score.gt_le_ge ..)
    rw [← Score.law_real_Ioi, ← Score.law_real_Ici, h.law]
    have : NullSingletonClass (gaussianReal 0 2) := nullSingletonClass_gaussianReal (by norm_num)
    exact (measureReal_congr Ioi_ae_eq_Ici).ge
  rw [← e]
  exact (Trials.gauge h.standard i).isCompl r

lemma Hits.complement {z : D} {read : Icon t → Score2 (RankUnit z)} (h : Hits k read v)
    (i c s) :
    let x := ((k.strip read i c).ge s).val
    let y := ((k.strip read i (!c)).ge (-s)).val
    Disjoint x y ∧ x ⊔ y = z := by
  have h := h.compl i c s
  exact ⟨disjoint_iff.mpr (congrArg RankUnit.val h.inf_eq_bot),
    congrArg RankUnit.val h.sup_eq_top⟩

end

abbrev Kit.piece (k : Kit t) i c s := (k.marker i c).ge s

namespace On

variable (h : On K k)
include h

lemma dry_complement (hb : B.mass < w) (i c s) :
    Disjoint ((k.piece i c s).dry w B) ((k.piece i (!c) (-s)).dry w B) ∧
    (k.piece i c s).dry w B ⊔ (k.piece i (!c) (-s)).dry w B = box t w B :=
  (h.dry hb).complement i c s

lemma wet_complement (hb : B.mass < w) (hp : p ∈ K.sig.good) (hab : a < b) (j) (i c s) :
    Disjoint ((k.piece i c s).wet w B p a b j) ((k.piece i (!c) (-s)).wet w B p a b j) ∧
    (k.piece i c s).wet w B p a b j ⊔ (k.piece i (!c) (-s)).wet w B p a b j =
      P.sp p a b (t.T w) (box t w B) :=
  (h.wet hb hp hab j).complement i c s

lemma lens_slot {C : Box L} {j r} (hb : B.mass < w) (hc : C.mass < w)
    (hp : p ∈ K.sig.good) (hl : Lens p j B C r) :
    P.sp p 0 r (t.T w) (box t w B) ≤ P.sp p 0 r (t.T w) (box t w C) := by
  rw [← (h.wet_complement hb hp hl.pos j default false 0).2,
    ← (h.wet_complement hc hp hl.pos 0 default false 0).2]
  exact sup_le_sup ((h.approved ..).travels.lens hb hc hp hl)
    ((h.approved ..).travels.lens hb hc hp hl)

lemma project (p) {u} (hb : B.mass < u) (hu : u ≤ w) (i c s) :
    (t.radTG p u w).push ((k.piece i c s).dry w B) = (k.piece i c s).dry u B := by
  have eq : (t.radTG p u w).push (box t w B) = box t u B :=
    (h.tape.slotScalar_projects p (B.mass_pos.trans hb).le hu).push hb.le
  have a := (h.approved i c s).travels.radix p hb hu
  have b := (h.approved i (!c) (-s)).travels.radix p hb hu
  obtain ⟨hd,hs⟩ := h.dry_complement hb i c s
  rw [← (h.dry_complement (hb.trans_le hu) i c s).2, Mor.push_sup] at eq
  have m := sup_inf_assoc_of_le
    ((t.radTG p u w).push ((k.piece i (!c) (-s)).dry w B)) a
  rw [eq, ← hs, inf_eq_right.mpr le_sup_left, (hd.symm.mono_left b).eq_bot, sup_bot_eq] at m
  exact m.symm

lemma specializes (hb : B.mass < w) (hp : p ∈ K.sig.good) (hab : a < b) (i c s) :
    P.sp p a b (t.T w) ((k.piece i c s).dry w B) = (k.piece i c s).wet w B p a b 0 := by
  have := h.tape.places.spec (mem_univ p)
  let x c s : Windows (P.place p) (t.T w) := fun a b => (k.piece i c s).wet w B p a b 0
  have slide c s : Slides (x c s) := fun j k l m =>
    (h.approved i c s).travels.slide hb hp j k l m
  have r := Slides.rectified (slide c s) (slide (!c) (-s)) (rectified_spec (P.spec p) (box t w B))
    (fun hb' => h.wet_complement hb hp hb' 0 i c s)
  refine r.exact_spec (s := P.spec p) ?_ ((h.approved i c s).bill.slow h.tape hb hp) hab
  intro a b c' d hab' e
  obtain ⟨hr,hi,hs,ht⟩ := h.kit.ferry.ok w p a b c' d (B.mass_pos.trans hb) hp hab' e
  exact ⟨_, hr, hi, hs, ht, (h.approved i c s).travels.move hb hp hab' e⟩

end On

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery
