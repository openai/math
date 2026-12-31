module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Impact
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MotionAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tail
import OAI.NumberTheory.Langlands.LatticeModifications.Gauge.Beat
import OAI.NumberTheory.Langlands.LatticeModifications.Agrees
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Surf

/-!
# Satellite displacement along meromorphic paths
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open AlgebraicGeometry.Langlands

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}


open Shape Profile Step _root_.OAI.NumberTheory.Langlands.Witt Gauge
open scoped Matrix
variable {f : Fan S} {e : Season f F} {T : Trait S} {N : Precision S}

private lemma wheel (h : e.Active T N)
    {Q : Osc F} (v : S.Rung → Q.W) (i : S.Panel) :
    ∃ b : EGauge i Q.WB, Agrees 1 b e.L ∧ ∀ g : Q.Hom F.osc,
      Gauge.map g.wb b = spoke e (WB.of ∘ g.w ∘ v) i := by
  let t := WittVector.teichmuller R.p (tooth e i)
  have tgate : t ∈ F.osc.bracket e.L := by
    apply F.osc.teich_mem_bracket.mpr
    have hd : Shape.Depths.const e.L ≤ gate e :=
      f.le_depths (by exact_mod_cast h.large) h.L_pos.le
    exact (h.dial i.1).norm i.2 |>.le.trans (Real.exp_le_exp.mpr (neg_le_neg (hd _ _)))
  refine ⟨Gauge.map WB.of ((edge i).upper (Q.incl.w t • row v i)),?_,fun g => ?_⟩
  · rewrite [← map_one (Gauge.map WB.of),← congr_integral_iff,Congr,map_one,map_upper]
    symm; refine Eq.trans (congrArg _ ?_) (upper_zero _)
    exact funext fun j => Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mul_mem_right _ _ (Q.incl.w_bracket _ tgate))
  · rewrite [map_upper,map_upper,spoke]
    apply congrArg; funext j
    simp only [Pi.smul_apply, smul_eq_mul,g.wb_of,map_mul,w_pull]
    rfl

variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

private lemma shake (h : e.Active T N)
    (x : e.C.Path A) {c r} (hc : MotionBounds S c)
    (hr : (4 + 2*c)*r ≤ e.L) (hx : x.tune.Size r)
    (v : S.Rung → (F.perf A).W) :
    ∃ y : e.C.Path A, y.voltage = x.voltage ∧
      (∀ {b N}, x.Harbor b N → y.Harbor b N) ∧
      ∀ z, Strike e (x.evalTune z) (y.evalTune z) (WB.of ∘ (F.eval z).w ∘ v) := by
  let d := e.L - r - c*r - c*r
  have hd : r < d := by
    unfold d; rcases hx.nonneg.eq_or_lt with q | q
    · rw [← q]; linarith [h.L_pos]
    · linarith
  choose b ab gb using wheel h v
  let m : S.Matrices (F.perf A).WB :=
    fun p => (fun j => (x.tune p).data.before j * b ⟨p,j⟩,(x.tune p).data.last)
  have hm : x.tune.data.Agrees m (d+c*r+c*r) := by
    refine ⟨fun p j => ?_,fun p => .refl ..⟩
    rewrite [show d+c*r+c*r=e.L-r from by unfold d; ring]
    simpa only [mul_one] using! (ab ⟨p,j⟩).mul_left (hx.data.before p j)
  obtain ⟨u,au,equ⟩ := (hc.solve hx (hd.trans_le
    (le_add_of_nonneg_right (mul_nonneg hc.pos.le hx.nonneg))) (.refl _ _) hm).exists
  obtain ⟨y,ky,rfl⟩ := hc.shadow hx (hx.nonneg.trans_lt hd) au

  refine ⟨y,ky.voltage.symm,ky.harbor,fun z => ?_⟩
  let g := F.eval z
  have k := ky.agrees.map g
  refine ⟨fun i => ?_, fun p => ?_, fun p => ⟨d-r,sub_pos.mpr hd,?_⟩⟩
  · change Gauge.map g.wb ((y.tune.data i.1).before i.2) =
      Gauge.map g.wb ((x.tune.data i.1).before i.2) * _
    rw [equ, ← gb, ← map_mul]; rfl
  · change Gauge.map g.wb (y.tune.data p).last = Gauge.map g.wb (x.tune.data p).last
    rw [equ]; rfl
  · exact (k.close p).beat ((hx.map g).close p) (sub_nonneg.mpr hd.le) (by linarith)

private lemma track {Q : Osc F} (p : Q.Hom F.osc)
    {s : ℝ} {q : F.W} (hq : q ∈ F.osc.bracket s)
    {m : Q.ball} (hm : ‖m‖ ≤ Real.exp (-s)) :
    ∃ v : Q.W, p.w v = q ∧ ∀ g : Q.Hom F.osc,
      ‖WB.of (g.w v)‖ ≤ Real.exp (-s) ∧
      ε F (WB.of (g.w v)) - g.ball m = (((WittVector.constantCoeff q : unitBall F.K) : F.K) - p.ball m) := by
  let u := WittVector.teichmuller R.p m
  let w := Q.incl.w (q - p.w u) + u
  refine ⟨w,?_,fun g => ⟨?_,?_⟩⟩
  · rw [show p.w w = _ from map_add ..,w_pull,sub_add_cancel]
  · have hu : u ∈ Q.bracket s := Q.teich_mem_bracket.mpr hm
    exact (Tags.mem_integralDepth_iff_mer _).mp (g.w_bracket _ (Ideal.add_mem _
      (Q.incl.w_bracket _ (Ideal.sub_mem _ hq (p.w_bracket _ hu))) hu))
  · rw [ε_of]
    suffices WittVector.constantCoeff (g.w w) - g.ball m =
        WittVector.constantCoeff q - p.ball m from congrArg Subtype.val this
    unfold w u
    rw [map_add,w_pull,w_teich,w_teich,map_add,map_sub]; simp

lemma eval_site {C : Scene S F} (x : C.Path A) (p) {u : C.Framed}
    (h : ∀ i, (x.evalTune p i).string = ((Tune.ofFramed u).mer i).string) :
    x.strings p = u.strings := by
  funext i
  apply Tags.String.map_toMer_injective _ _
  refine (x.match_strings p i).trans ?_
  exact (h i).trans (Tags.Framed.map_string _ _)

lemma eval_site_of {C : Scene S F} (x : C.Path A) (p) {u : C.Framed}
    (h : x.evalTune p = (Tune.ofFramed u).mer) :
    x.strings p = u.strings :=
  eval_site x p (by intro i; rw [h])

@[expose] def Drifted (e : Season f F) (a : S.Changes F.osc.WB) (z : S.Rung → F.K)
    (v : S.Rung → unitBall F.K) : Prop :=
  ∀ i j, ‖((row v i j : unitBall F.K) : F.K) -
        (((edge i).rim (Gauge.map (ε F) (socket a i))) *ᵥ row z i) j‖ ≤
          Real.exp (-(e.L/2))

/-- Given central path of small size `r` through a cable site `b`, with
vector `m` of fixed positive depth along the path, one obtains a
satellite path through the second site. Where the central path has
a compatible actual frame, the pair has a compatible actual cable. -/
lemma tremor (h : e.Active T N) (hc : BoxReady e.C)
    {c} (motion : MotionBounds S c)
    {r s} (hs : 0 < s) (hl : s ≤ e.L) (hr : (4+2*c)*r ≤ s)
    {x : e.C.Path A} (hx : x.tune.Size r)
    {m : S.Rung → (F.perf A).ball} (hm : ∀ j, ‖m j‖ ≤ Real.exp (-s))
    (b : Cradle e) {p}
    (hx₀ : x.evalTune p = (Tune.ofFramed b.x).mer)
    (hm₀ : ∀ j, (F.eval p).ball (m j) = b.vec j) :
    ∃ y : e.C.Path A, y.voltage = x.voltage ∧
      (∀ {b N}, x.Harbor b N → y.Harbor b N) ∧
      y.strings p = b.second.strings ∧
      ∀ (z) {a} {u : e.C.Framed}, (x.evalTune z).Transfer (Tune.ofFramed u).mer a →
        a.Pole r → ∃ q : Cable S F, y.strings z = (sat e u q).strings ∧
          Drifted e a (fun j => (F.eval z).ball (m j)) (zeroeth q) := by
  have hb (j) : ‖b.vec j‖ ≤ Real.exp (-s) := by
    rw [← hm₀]
    exact ((F.eval p).bound (m j)).trans (hm j)
  obtain ⟨q,eq,hq,vq⟩ := recenter h hc b hs hl hb
  choose v eval k using fun j => track (F.eval p) (hq j) (hm j)
  obtain ⟨y,volt,hb,strike⟩ := shake h x motion (hr.trans hl) hx v
  refine ⟨y,volt,hb,?_,fun z a u he ha => ?_⟩
  · refine (eval_site_of y p ?_).trans eq
    apply Strike.actual h
    rw [← hx₀,← show (F.eval p).w ∘ v = q from funext eval]
    exact strike p
  · have h4 : 4*r ≤ s := by nlinarith [motion.pos,hx.nonneg]
    obtain ⟨q,eq',move⟩ := impact (z := fun j => (F.eval z).ball (m j)) h hc
      (strike z) he ha (h4.trans hl)
      (fun j => (k j (F.eval z)).1.trans (Real.exp_le_exp.mpr (by linarith)))
      (fun j => by
        simp only [Function.comp_apply]
        rw [(k j (F.eval z)).2,hm₀]
        exact vq j)
    exact ⟨q,eval_site y z eq',move⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
