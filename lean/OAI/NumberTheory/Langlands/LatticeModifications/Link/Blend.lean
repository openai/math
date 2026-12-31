module

public import OAI.NumberTheory.Langlands.LatticeModifications.Perturb
public import OAI.NumberTheory.Langlands.LatticeModifications.FerryDust
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittBox
import OAI.NumberTheory.Langlands.LatticeModifications.LiftBox
import OAI.NumberTheory.Langlands.Witt.BracketTheory
import OAI.NumberTheory.Langlands.LatticeModifications.Step.Square
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Pixel
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed.Feels.Miss

@[expose] public noncomputable section

/-!
## Slide — Aligning residual frames

Given a pair of residual frames matched through a positive depth, we
choose an actual actor which aligns the first with the second through
that depth. We record this on pixels and on adapted incoming frames.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open AG Wall Shape _root_.CategoryTheory Scene

variable {R : Roster} {S : Shape R} {O : Layer S}
    {F : FieldOver R.toGround}

abbrev Slide (S : Shape R) (F : FieldOver R.toGround) := (residual S F).Framed

lemma Spring.hazy {G : Ground} {F : FieldOver G} (s : Spring F)
    (x : unitBall F.K) (d : ℝ) :
    x ∈ haze s.env d ↔ ‖x‖ ≤ Real.exp (-(d * s.v)) := by
  rcases eq_or_ne x 0 with rfl|n
  · exact iff_of_true (Ideal.zero_mem _) (by rw [norm_zero]; positivity)
  rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr n)]
  change (x ≠ 0 → d ≤ -Real.log ‖x‖ / s.v) ↔ _
  rw [imp_iff_right n, le_div_iff₀ s.pos]; constructor <;> intro <;> linarith

open Gauge

lemma Slide.latent (i : R.I) :
    ((residual S F).tags i).BoxOK F.depth R.p :=
  Tags.ofTag_boxOK ..

abbrev Prep (x : Slide S F) (j : S.Panel) := (x j.1).tail j.2

namespace Slide

open ArithmeticGeometry.Langlands

variable (x y : Slide S F) {d : ℝ}

private def Veil (d : ℝ) : Prop :=
  ∀ i, Tags.Framed.Box F.depth (fun _ => d) (x i) (y i)

private lemma prep (p : 0 < d) (h : Veil x y d) (j) :
    Congr (F.depth d) (Prep x j) (Prep y j) := by
  rcases j with ⟨i,j⟩
  have eq := ((h i).data.map (I:=F.depth) (algebraMap _ _) (fun _ => le_rfl)).before j
  refine Congr.mul ?_ eq
  cases j
  · exact (h i).latFrame (latent i).toDepthOK (Depths.Native.const p i) _
  · rfl

private lemma through (p : 0 < d) (h : (residual S F).Near (.const d) x.strings y.strings) :
    ∃ z : Slide S F, Veil y z d ∧ x.strings = z.strings := by
  have aux (i) := Tags.Framed.exists_perturb (latent i)
    (Depths.Native.const p i) (y i) _ (h.symm i)
  choose v w eq using aux
  exact ⟨_,fun i => Tags.Framed.perturb_box (latent i).toDepthOK
    (Depths.Native.const p i) _ (w i), (funext eq).symm⟩

private lemma eye_close (h : Veil x y d) (b i) :
    x.data.eye b i - y.data.eye b i ∈ Tags.integralDepth R.p F.K d := by
  have block (k : S.Block) : Congr (Tags.integralDepth R.p F.K d)
      (x.data.block k) (y.data.block k) := by
    rw [← Tags.comap_depth]
    rcases k with ⟨i,j⟩|i
    · exact (h i).data.before j
    · exact (h i).data.last
  apply Ideal.Quotient.eq.mp
  rw [← Matrices.eye_map, ← Matrices.eye_map]
  congr 1
  apply Matrices.ext_block
  intro k
  rw [Matrices.block_map,Matrices.block_map]
  exact block k

-- First-coefficient estimate applies to all coefficients.
lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Link.Spring.hazy_witt {G : Ground} {F : FieldOver G} (s : Spring F)
    {u v : F.W} {d} (h : u - v ∈ Tags.integralDepth G.p F.K (d*s.v)) (i) :
    u.coeff i - v.coeff i ∈ haze s.env d := by
  have k := (Witt.coeff_deep_congr ..).mpr (Witt.coeff_deep_of_bracket h) i
  rw [s.hazy]
  unfold Deep pRad at k
  have p : (1 : ℝ) < G.p := by exact_mod_cast (Fact.out : G.p.Prime).one_lt
  rwa [Real.rpow_def_of_pos (by positivity),mul_neg,
    mul_div_cancel₀ _ (Real.log_pos p).ne'] at k

private lemma cell (l : ℕ) (i : S.camera l) :
    S.pixel i ((S.forget le_top).app x.pilot.data) =
    (x.data.eye i.1 i.2.1).coeff i.2.2 := by
  -- same low jet computation as Mer.snapshot_full
  have e : S.snapshot ((S.forget le_top).app x.pilot.data) =
      Matrices.map (JetRing.of (l:=(l : ℕ∞))) x.data := by
    rw [← x.pilot_full]
    refine congrArg (fun f => Matrices.map f x.pilot.data)
      (show (JetRing.map _).comp (JetRing.lower le_top) =
        JetRing.of.comp (R.unjet _) from ?_)
    apply RingHom.ext
    intro z
    obtain ⟨a,rfl⟩ := JetRing.of_surjective z
    rw [RingHom.comp_apply,RingHom.comp_apply,Ground.unjet_of,
      JetRing.lower_of,JetRing.map_of]
  rw [pixel,e,Matrices.eye_map,JetRing.coeff_of]


lemma turn (s : Spring F) {g} (p : 0 < g * s.v)
    (h : (residual S F).Near (.const (g * s.v)) x.strings y.strings) :
    ∃ a, ∃ ha : (a : S.Actor ⊤ F.ring).Fits 0,
      (∀ O i,
        S.pixel i (lensBase O (ha.act x.pilot.data)) -
        S.pixel i (lensBase O y.pilot.data) ∈ haze s.env g) ∧
      (∀ j, Congr (F.depth (g * s.v))
        (Prep y j * Gauge.map (algebraMap _ _) (cogW a j)) (Prep x j)) := by
  have ha : (residual S F).At (qVal 0) := by
    intro j
    change (R.p : F.W) = (R.p : F.W) - WittVector.teichmuller R.p (core.proj R.p F.ring 0)
    rw [map_zero,WittVector.teichmuller_zero,sub_zero]
  obtain ⟨z,m,e⟩ := through x y p h
  obtain ⟨u,rfl⟩ := Framed.exists_act e
  obtain ⟨a,fit,rfl⟩ := (Scene.clutch _ ha).changeActor_surj u
  refine ⟨a,fit, ?_, ?_⟩
  · have w := Framed.pilot_act ha (S.map_input_zero _) x fit
    intro O i
    have eq : (Framed.pilot _).data = fit.act x.pilot.data := congrArg Pilot.data w
    rw [← eq,lensBase,lensBase,cell,cell]
    apply s.hazy_witt
    rw [← neg_sub]
    exact neg_mem (eye_close _ _ m _ _)
  · rintro ⟨i,j⟩
    refine (Congr.mul (prep _ _ p m ⟨i,j⟩) (.refl ..)).trans ?_
    exact congrArg _ (Tags.Framed.tail_act (((Scene.clutch _ ha).changeActor fit) i) (x i) j)

end Slide
end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Pan — Pan transition through residual depth

For a single edge. Two central frames and two perturbations. If
both pairs of post lattices agree through depth excess, then after
alignment at the pre-edge, perturbation directions are matched
to first order.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link
open Wall Shape _root_.CategoryTheory Scene Gauge _root_.WittVector
open scoped Matrix

attribute [local instance_reducible] FieldOver.valEnv

variable {G : Ground} {F : FieldOver G}

def Spring.vl (s : Spring F) (x : F.ring) : ℝ :=
  s.env.val (s.env.ι x)

lemma Spring.vl_mul (s : Spring F) {x y : F.ring} (hx : x ≠ 0) (hy : y ≠ 0) :
    s.vl (x * y) = s.vl x + s.vl y := by
  rw [vl,s.env.ι_mul,s.env.val_mul (s.env.ι_eq_zero.not.mpr hx)
    (s.env.ι_eq_zero.not.mpr hy)]
  rfl

variable {n : ℕ} {E : Type} (e : Step n E)

def jog (z : F.Frameˣ) (x : Gauge n E F.Frame) (v : e.UpperIdx → F.ring) :=
  Coset.mk F.W (x * Gauge.map (algebraMap F.W F.Frame)
    (e.upper (fun i => teichmuller G.p (v i))) * e.diag z)

open Coset

lemma pan (s : Spring F) {d b : ℝ} {z : F.Frameˣ}
    (hz : algebraMap F.W F.Frame (G.p : F.W) = z.val)
    {x y : Gauge n E F.Frame} {g : Gauge n E F.W}
    (h : Congr (F.depth (d * s.v)) (x * Gauge.map (algebraMap _ _) g) y)
    (k : Close (F.depth (d * s.v))
      (Coset.mk F.W (x * e.diag z)) (Coset.mk F.W (y * e.diag z)))
    {a : F.ring} (m : b ≤ s.vl a) (db : s.vl a + b ≤ d) (ha : a ≠ 0)
    {v w : e.UpperIdx → F.ring}
    (moved : Close (F.depth (d * s.v))
      (jog e z x (a • v)) (jog e z y (a • w))) (i) :
    (e.rim (Gauge.map constantCoeff g) *ᵥ w) i - v i ∈ haze s.env b := by
  let J : Ideal F.W := Ideal.comap constantCoeff (haze s.env (s.vl a + b))
  have inc : (F.depth (d * s.v)).comap (algebraMap F.W F.Frame) ≤ J := by
    rw [Tags.comap_depth]
    intro z hz
    refine haze_anti s.env db (show constantCoeff z ∈ haze s.env d from ?_)
    simpa only [constantCoeff_apply, zero_coeff, sub_zero] using!
      s.hazy_witt (u:=z) (v:=0) (by rwa [sub_zero]) 0
  have p : (G.p:F.W) ∈ J := by
    rw [show J = _ from rfl,Ideal.mem_comap]
    rw [map_natCast,CharP.cast_eq_zero]
    exact Ideal.zero_mem _
  have ct (u : F.ring) : constantCoeff (teichmuller G.p u) = u := by simp [constantCoeff_apply]
  have aa : teichmuller G.p a * teichmuller G.p a ∈ J := by
    rw [show J = _ from rfl, Ideal.mem_comap]
    rw [map_mul,ct]
    intro n
    change _ ≤ s.vl (a*a)
    rw [s.vl_mul ha ha]
    gcongr
  let V := fun i => teichmuller G.p (v i)
  let W := fun i => teichmuller G.p (w i)
  have mul (u : e.UpperIdx → F.ring) :
      teichmuller G.p a • (fun j => teichmuller G.p (u j)) =
      (fun j => teichmuller G.p ((a • u) j)) :=
    funext fun _ => (map_mul ..).symm
  have r : teichmuller G.p a * (V i - (e.rim g *ᵥ W) i) ∈ J :=
    Step.through_square hz h k V W (by dsimp [V,W]; rw [mul,mul]; exact moved) J inc p aa i
  have eq :
      constantCoeff ((e.rim g *ᵥ W) i) = (e.rim (Gauge.map constantCoeff g) *ᵥ w) i := by
    rw [← Step.map_rim]
    simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,W,ct,
      Matrix.map_apply]
  rw [show J = _ from rfl, Ideal.mem_comap] at r
  unfold V at r
  rw [map_mul,map_sub,ct,ct,eq] at r
  rw [← neg_sub]
  apply neg_mem
  intro n
  exact le_of_add_le_add_left ((r (mul_ne_zero ha n)).trans_eq (s.vl_mul ha n))

end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Blend — Comparing two grids

Through two close matches: the central strings and their tilts.
Here the tilt information can even just be given at each edge.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link
open AG Space Wall Shape Scene Coset _root_.CategoryTheory Insertion
open scoped Matrix

variable {R : Roster} {S : Shape R} {O : Layer S}
    {F : FieldOver R.toGround} (s : Spring F)

namespace Slide

variable (x : Slide S F) (δ : R.meadow S.Rung F.ring)

def tilt (j : S.Panel) :=
  jog ((S.profile j.1).step j.2) (((residual S F).tags j.1).z j.2)
    (Prep x j) (cell δ j)

private lemma post {x y : Slide S F} {d}
    (h : (residual S F).Near (.const d) x.strings y.strings)
    (j : S.Panel) :
    let z := ((residual S F).tags j.1).z j.2
    let e := (S.profile j.1).step j.2
    Close (F.depth d) (Coset.mk F.W (Prep x j * e.diag z))
      (Coset.mk F.W (Prep y j * e.diag z)) := by
  have p := (h j.1).post j.2
  unfold Framed.strings at p
  rw [Tags.Framed.string_post, Tags.Framed.string_post,
    Tags.Framed.post_eq_tail,Tags.Framed.post_eq_tail] at p
  exact p

end Slide

private lemma associate {k : Type} [Field k] (A : ValEnv k)
    (x y : A.R) (hx : x ≠ 0) (hy : y ≠ 0)
    (eq : A.val (A.ι x) = A.val (A.ι y)) :
    Associated x y := by
  wlog d : x ∣ y generalizing x y
  · exact (this y x hy hx eq.symm ((ValuationRing.dvd_total ..).resolve_left d)).symm
  obtain ⟨a,rfl⟩ := d
  have v := A.ι_eq_zero.not.mpr (right_ne_zero_of_mul hy)
  rw [A.ι_mul,A.val_mul (A.ι_eq_zero.not.mpr hx) v] at eq
  have h := (A.val_eq_zero_iff v).mp (by linarith only [eq])
  exact ⟨h.unit,rfl⟩

private lemma share {y : S.sailSpace F.ring}
    {δ : R.meadow S.Rung F.ring} (e : Bridle y δ) (m : S.Panel → F.ring)
    (eq : ∀ j, m j ≠ 0 ∧ e.m j ≠ 0 ∧ s.vl (m j) = s.vl (e.m j)) :
    ∃ e' : Harness y, ∀ j, m j • e'.vec j = cell δ j := by
  have h (j) : ∃ a : (F.ring)ˣ, m j * a = e.m j :=
    associate s.env _ _ (eq j).1 (eq j).2.1 (eq j).2.2
  choose a ha using h
  refine ⟨⟨fun j => (e.e j).scale (a j)⁻¹⟩, fun j => funext fun i => ?_⟩
  change m j * (((↑(a j)⁻¹⁻¹ : F.ring)) * e.toHarness.vec j i) = _
  rw [inv_inv,← mul_assoc,ha,e.eqn]

variable [IsIso O.forget] {f : Fan S} {w : f.Wrap} {h : (1 : ℕ∞) ≤ O.level}
    {J C I : Type} [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C] [Nonempty C]
    {D : Dialect J C S.Panel I} {v : Wax w h D}

lemma blend {b g} (dust : v.Dust b) (drive : v.Drive) (pg : 0 < g) (bg : b ≤ g)
    {x x' : Slide S F}
    (near : (residual S F).Near (.const (g*s.v)) x.strings x'.strings)
    {y y' : S.sailSpace F.ring} {δ δ' : R.meadow S.Rung F.ring}
    (e : Bridle y δ) (e' : Bridle y' δ')
    (m : ∀ j, e.m j ≠ 0 ∧ e'.m j ≠ 0 ∧ s.vl (e.m j) = s.vl (e'.m j))
    (angle : ∀ j, b ≤ s.vl (e.m j) ∧ ∃ d ≤ g, s.vl (e.m j) + b ≤ d ∧
      Close (F.depth (d*s.v)) (x.tilt δ j) (x'.tilt δ' j)) (z) :
    (v.grille s x.pilot.data y z).Through (v.grille s x'.pilot.data y' z) D.τ := by
  obtain ⟨a,ha,base,edge⟩ := x.turn x' s (mul_pos pg s.pos) near
  obtain ⟨r,t,price,image⟩ := drive s x.pilot.data ha e.toHarness
  obtain ⟨u,read⟩ := share s e' _ m
  rw [Wax.grille,price]
  refine dust s _ _ t u (fun i => haze_anti _ bg (base O i)) ?_ z
  intro j i
  rw [image]
  obtain ⟨lo,d,dg,le,match_⟩ := angle j
  have hlt := F.depth_anti (mul_le_mul_of_nonneg_right dg s.pos.le)
  refine pan _ s (((residual S F).tags j.1).z_val j.2).symm
    ((edge j).mono hlt) ((Slide.post near.symm j).mono hlt)
    lo le (m j).1 ?_ i
  rw [read, show e.m j • e.toHarness.vec j = cell δ j from funext fun _ => (e.eqn ..).symm]
  exact match_.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Leap — Reading the Stroke

Given two Slides one a triangular perturbation from the other,
one can recover depths through all native levels on the pair;
and once a level d is confirmed, each panel past the output depth
through the input depth can be checked individually.

All in spring normalized units.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open Wall Shape Scene _root_.CategoryTheory

variable {R : Roster} {S : Shape R}
    {F : FieldOver R.toGround}
    (s : Spring F)

def strokes (δ : R.meadow S.Rung F.ring)
    (i : R.I) (c : (S.profile i).SliceIdx) : F.W :=
  WittVector.teichmuller R.p (cell δ ⟨i,c.1⟩ c.2)

structure Leap (x y : Slide S F) (δ : R.meadow S.Rung F.ring) : Prop where
  small (j i) : ‖(cell δ j i : unitBall F.K)‖ < 1
  eq (i) : y i = (x i).perturb F.depth (strokes δ i)

def outlet (d : S.Depths) (j : S.Panel) :=
  d j.1 ((S.profile j.1).outIdx j.2)

def Flows (d : S.Depths) (t : ℝ) : S.Panel → Prop
  | ⟨i,.inl j⟩ => t ≤ d i (.inl j.castSucc)
  | ⟨_,.inr _⟩ => True

namespace Spring

def wind (d : S.Depths) : S.Depths := fun i j => d i j * s.v

lemma wind_mono : Monotone (wind (S:=S) s) :=
  fun _ _ l i j => mul_le_mul_of_nonneg_right (l i j) s.pos.le

lemma wind_native {d : S.Depths} (n : d.Native) : (s.wind d).Native :=
  fun i => ⟨fun j => mul_pos ((n i).pos j) s.pos,
    fun j => mul_le_mul_of_nonneg_right ((n i).leg j) s.pos.le,
    (mul_le_mul_of_nonneg_right (n i).cut s.pos.le).trans_eq (mul_assoc ..)⟩

def Deep (δ : R.meadow S.Rung F.ring) (t : ℝ) (j : S.Panel) : Prop :=
  ∀ i, cell δ j i ∈ haze s.env t

abbrev Along (x y : Slide S F) (d : S.Depths) :=
  (residual S F).Near (s.wind d) x.strings y.strings

end Spring

abbrev output (x : Slide S F) (j : S.Panel) := (x j.1).string.post j.2

namespace Leap

variable {x y : Slide S F} {δ : R.meadow S.Rung F.ring} {d : S.Depths}
    (l : Leap x y δ) (n : d.Native)

include l n

lemma knot :
    s.Along x y d ↔ ∀ j, s.Deep δ (outlet d j) j := by
  have h (i) : Tags.String.Box F.depth (s.wind d i)
      (x i).string (y i).string ↔ ∀ k, s.Deep δ (outlet d ⟨i,k⟩) ⟨i,k⟩ := by
    rw [l.eq]
    refine (Tags.pixel (x i) (s.wind_native n i)
      (z:=fun c => cell δ ⟨i,c.1⟩ c.2) (fun _ => l.small ..)).trans ?_
    exact ⟨fun a k b => (s.hazy ..).mpr (a ⟨k,b⟩), fun a c => (s.hazy ..).mp (a c.1 c.2)⟩
  exact ⟨fun a j => (h j.1).mp (a _) j.2, fun a i => (h i).mpr fun k => a _⟩

open Coset

lemma reads (a : s.Along x y d) (j) {t} (f : Flows d t j) :
    Close (F.depth (t*s.v)) (x.tilt δ j) (output y j) ∧
      (Close (F.depth (t*s.v)) (output x j) (output y j) ↔ s.Deep δ t j) := by
  have fe : (x j.1).Feels j.2 (F.depth (t*s.v)) (y j.1).string
      (fun k => strokes δ j.1 ⟨j.2,k⟩) := by
    rw [l.eq]
    refine Tags.Framed.feels_perturb (Slide.latent _).toDepthOK
      (s.wind_native n _) ?_ ?_
    · intro c
      have h := (l.knot s n).mp a ⟨j.1,c.1⟩ c.2
      dsimp only
      rw [Tags.comap_depth]
      exact Tags.teich_integralDepth.mpr ((s.hazy ..).mp h)
    · rcases j with ⟨i,j|j⟩
      · exact F.depth_anti (mul_le_mul_of_nonneg_right f s.pos.le)
      · trivial
  refine ⟨fe,fe.close_iff.trans (forall_congr' fun i => ?_)⟩
  rw [Tags.comap_depth,s.hazy,← Tags.teich_integralDepth (p:=R.p)]
  exact ⟨Tags.teich_recover ((residual S F).tag j),
    fun h => (show Tags.integralDepth _ _ _ ≤ _ from le_sup_left) h⟩

end Leap

open Coset

/-- Near through depth r after spring scaling, on both lanes. -/
structure Pairing (x y x' y' : Slide S F) (r : ℝ) : Prop where
  left : s.Along x x' (.const r)
  right : s.Along y y' (.const r)

namespace Pairing

variable {s} {x y x' y' : Slide S F} {r : ℝ}

lemma symm (p : Pairing s x y x' y' r) : Pairing s x' y' x y r :=
  ⟨p.left.symm,p.right.symm⟩

lemma down (p : Pairing s x y x' y' r) {d} (h : d ≤ Depths.const r) :
    s.Along x y d ↔ s.Along x' y' d :=
  let l := p.left.mono (s.wind_mono h)
  let m := p.right.mono (s.wind_mono h)
  ⟨fun a => l.symm.trans (a.trans m),fun a => l.trans (a.trans m.symm)⟩

lemma reads (p : Pairing s x y x' y' r)
    {δ δ'} (l : Leap x y δ) (l' : Leap x' y' δ')
    {d} (h : d ≤ Depths.const r) (n : d.Native)
    (a : s.Along x y d) (j) {t} (f : Flows d t j) (lt : t ≤ r) :
    Close (F.depth (t*s.v)) (x.tilt δ j) (x'.tilt δ' j) ∧
      (s.Deep δ t j ↔ s.Deep δ' t j) := by
  have k := F.depth_anti (mul_le_mul_of_nonneg_right lt s.pos.le)
  have w := ((p.left j.1).post j.2).mono k
  have e := ((p.right j.1).post j.2).mono k
  obtain ⟨b,hb⟩ := l.reads s n a j f
  obtain ⟨c,hc⟩ := l'.reads s n ((p.down h).mp a) j f
  rw [← hb,← hc]
  exact ⟨b.trans (e.trans c.symm),
    fun q => w.symm.trans (q.trans e),fun q => w.trans (q.trans e.symm)⟩

end Pairing
end OAI.NumberTheory.Langlands.LatticeModifications.Link
