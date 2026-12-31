module

public import OAI.NumberTheory.Langlands.BankAPI
public import OAI.NumberTheory.Langlands.DelayData.MovesDef
import OAI.NumberTheory.Langlands.BUP.UltraPass
import OAI.NumberTheory.Langlands.PhaseLaw.PhaseLimit
import OAI.NumberTheory.Langlands.Price.Regular.Phase
import OAI.NumberTheory.Langlands.Price.Regular
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Vertical pass criterion for boundary ports

We compare delayed prices. At frame one, an evaluation/input displays,
giving exact test equality on the relevant objects. The goal is to send
centered objects to centered objects also upon further squeezing one
vertical frame to zero.

At intermediate vertical frames, the BUP stays fixed and the charge
change is classical. This gives mass bounds on centered objects via
a quadrant estimate. At zero, the representatives cannot gain mass,
hence the mass equals the real charge. Paired with global phase
bounds this recovers the centered assertion.

This bypasses direct commutation of limits, and works without actual
functors on BUPs at intermediate steps.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open DG CategoryTheory Filter Topology

namespace Price

variable {A : TriCat.{0}} (P : Price A) {X : A}

lemma upper_quadrant (h : P.Ioc 0 (1/2) X) :
    P.mass X ≤ (P.Z X).re + (P.Z X).im := by
  have k : P.Ioc (1/4 - 1/4) (1/4 + 1/4) X := by norm_num; exact h
  have i := P.cos_mul_mass_le_narrow (by norm_num) (by norm_num) k
  rw [turnRe_change _ 0, turnRe_zero_left, turnIm_zero_left, zero_sub, mul_neg,
    Real.cos_neg, Real.sin_neg, mul_one_div, Real.cos_pi_div_four, Real.sin_pi_div_four] at i
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.sqrt 2 / 2)
  linarith

lemma lower_quadrant (h : P.Ioc (-(1/2)) 0 X) :
    P.mass X ≤ (P.Z X).re - (P.Z X).im := by
  have k : P.Ioc (-(1/4) - 1/4) (-(1/4) + 1/4) X := by norm_num; exact h
  have i := P.cos_mul_mass_le_narrow (by norm_num) (by norm_num) k
  rw [turnRe_change _ 0, turnRe_zero_left, turnIm_zero_left, zero_sub, neg_neg,
    mul_one_div, Real.cos_pi_div_four, Real.sin_pi_div_four] at i
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.sqrt 2 / 2)
  linarith

lemma vertical_mass (Q : Price A) (x : P.Center X)
    (d : P.Disp Q (1/2)) (y : ℝ) (hy : 0 < y)
    (r : ∀ X, (Q.Z X).re = (P.Z X).re) (i : ∀ X, (Q.Z X).im = y * (P.Z X).im) :
    Q.mass X ≤ (P.Z X).re + y * P.mass X := by
  have high0 (X) : P.High 0 X ↔ Q.High 0 X :=
    d.same_cut (by norm_num) fun Y => by
      rw [turnIm_zero_left, turnIm_zero_left, i, mul_pos_iff_of_pos_left hy]
  have highL (X) : P.High (-(1/2)) X ↔ Q.High (-(1/2)) X :=
    d.same_cut (by norm_num) fun Y => by
      rw [← zero_sub, turnIm_sub_half, turnIm_sub_half, turnRe_zero_left, turnRe_zero_left, r]
  have highU (X) : P.High (1/2) X ↔ Q.High (1/2) X :=
    d.same_cut (by norm_num) fun Y => by
      rw [← zero_add ((1:ℝ)/2), turnIm_add_half, turnIm_add_half, turnRe_zero_left, turnRe_zero_left, r]
  obtain ⟨a,b,t⟩ := P.exists_cut 0 X
  change P.IsCut 0 a X b at t
  have q : Q.IsCut 0 a X b := ⟨(high0 _).mp t.high, (low_congr high0).mp t.low,t.ext⟩
  have top : P.Low (1/2) X := P.low_mono x.2 (by norm_num)
  have u := Q.upper_quadrant (X := a) ⟨q.high,(low_congr highU).mp (t.low_A top)⟩
  have l := Q.lower_quadrant (X := b) ⟨(highL _).mp (t.high_B x.1), q.low⟩
  have m (Y) := abs_le.mp ((Complex.abs_im_le_norm _).trans (P.norm_Z_le_mass Y))
  rw [r, i] at u l
  rw [Q.mass_split q, P.mass_split t, P.add t.ext, Complex.add_re]
  linarith [mul_le_mul_of_nonneg_left (m a).2 hy.le, mul_le_mul_of_nonneg_left (m b).1 hy.le]

lemma center_of_tight (g : P.Ge (-1) X) (l : P.Low 1 X) (m : P.mass X ≤ (P.Z X).re) :
    P.Center X := by
  have u (Y) := (Complex.re_le_norm _).trans (P.norm_Z_le_mass Y)
  have z (Y) (h : P.mass Y ≤ 0) := (P.mass_eq_zero_iff).mp (h.antisymm (P.mass_nonneg _))
  constructor
  · let t := P.cut (-(1/2)) X
    refine t.high_iff.mpr (z _ ?_)
    have a := P.turnIm_nonpos_closed ⟨?_, t.low⟩
    · rw [← zero_sub ((1:ℝ)/2), turnIm_sub_half, turnRe_zero_left] at a
      rw [P.mass_split t, P.add t.ext, Complex.add_re] at m
      linarith [u (P.upper (-(1/2)) X)]
    · exact fun _ h => (t.ge_of_ge g).2 (h.trans (by norm_num))
  · refine P.low_mono (p := 1/2) ?_ (by norm_num)
    let t := P.cut (1/2) X
    refine t.low_iff.mpr (z _ ?_)
    have a := P.turnIm_nonneg ⟨t.high,P.low_mono (t.low_A l) (by norm_num)⟩
    rw [← zero_add ((1:ℝ)/2), turnIm_add_half, turnRe_zero_left] at a
    rw [P.mass_split t, P.add t.ext, Complex.add_re] at m
    linarith [u (P.lower (1/2) X)]

end Price

namespace Probe

open Price

variable {I : Type} {U : UFrame I}
  {A B : TriCat.{0}} {P : Price A} {Q : Price B}
  {C D : DGCat.{0}} [Stable C] [Stable D]

public section

/-- Transfer into an intermediate frame-one delay. -/
structure Inlay (d : DelayedPrice C.triCat) (m : DelayedPrice D.triCat)
    (f : C.triCat ⥤ D.triCat) : Prop where
  moves : d.Moves m.toDelayData f 0 1
  z (X) : m.Z (f.obj X) = d.Z X
  test (X p) : m.r p (f.obj X) = d.r p X

/-- Further vertical squeezing to a boundary. -/
structure Glaze (m e : DelayedPrice D.triCat) : Prop where
  real (Y) : (e.Z Y).re = (m.Z Y).re
  moves : m.Moves e.toDelayData (𝟭 _) (1/2) 1
  middle (y : ℝ) : 0 < y → y ≤ 1 → ∃ t : DelayedPrice D.triCat,
    m.Moves t.toDelayData (𝟭 _) (1/2) 1 ∧ t.Moves m.toDelayData (𝟭 _) (1/2) (1/y) ∧
    t.Moves e.toDelayData (𝟭 _) (1/2) 1 ∧
    ∀ Y, t.Z Y = ⟨(m.Z Y).re, y * (m.Z Y).im⟩

end

variable {d : DelayedPrice C.triCat} {m e : DelayedPrice D.triCat}

lemma pushes {f δ k} (h : d.Moves m.toDelayData f δ k) :
    (portSeries U d).Moves (portSeries U m) (fun _ => f) δ k := .of_forall fun _ => h

variable [U.CI] [BUP.Law]

lemma numeric {K : BUP U (fun _ => C)} {L : BUP U (fun _ => D)}
    (a : K.Matches (portSeries U d)) (b : L.Matches (portSeries U m))
    {E : Type} [TopologicalSpace E] [T2Space E] {v w : ℂ → E}
    {x y X Y} (hx : K.RawRep x X) (hy : L.RawRep y Y)
    (c : Continuous v) (c' : Continuous w) (r : ∀ i, v (m.Z (y i)) = w (d.Z (x i))) :
    v (b.quotePrice.Z Y) = w (a.quotePrice.Z X) :=
  tendsto_nhds_unique (((c.tendsto _).comp (hy.tendsto_charge b)).congr r)
    ((c'.tendsto _).comp (hx.tendsto_charge a))

lemma Glaze.passes (h : Glaze m e) {K L : BUP U (fun _ => D)}
    (a : K.Matches (portSeries U m)) (b : L.Matches (portSeries U e))
    {x X Y} (hx : K.RawRep x X) (hy : L.RawRep x Y) :
    (b.quotePrice.Z Y).re = (a.quotePrice.Z X).re ∧
    (a.quotePrice.Center X → b.quotePrice.Center Y) := by
  have real := numeric a b hx hy Complex.continuous_re Complex.continuous_re (fun _ => h.real _)
  refine ⟨real, fun g => b.quotePrice.center_of_tight ?_ ?_ ?_⟩
  · have j := hx.move_ge a b (pushes h.moves) hy (a.quotePrice.high_ge g.1)
    norm_num at j
    exact j
  · exact b.quotePrice.low_mono (hx.move_low a b (pushes h.moves) hy g.2) (by norm_num)
  · rw [real]
    have lim : Tendsto (fun y => (a.quotePrice.Z X).re + y * a.quotePrice.mass X)
        (𝓝[>] 0) (𝓝 (a.quotePrice.Z X).re) := by
      have hz : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (hz.mul_const (a.quotePrice.mass X)).const_add (a.quotePrice.Z X).re
    refine ge_of_tendsto lim ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 from one_pos)] with y yy
    obtain ⟨t,p,q,r,z⟩ := h.middle y yy.1 yy.2
    have c := a.pass (pushes p) (pushes q)
    have mass := hx.move_mass c b (pushes r) hy
    rw [one_mul] at mass
    refine mass.trans (a.quotePrice.vertical_mass c.quotePrice g
      (a.pass_sends c (pushes p)).disp _ yy.1 ?_ ?_)
    · intro Z
      obtain ⟨_,j⟩ := a.exists_rawRep Z
      exact numeric a c j j Complex.continuous_re Complex.continuous_re (fun _ => by rw [z])
    · intro Z
      obtain ⟨_,j⟩ := a.exists_rawRep Z
      exact numeric a c j j Complex.continuous_im (continuous_const.mul Complex.continuous_im)
        (fun _ => by rw [z]; rfl)

lemma Inlay.passes {f} (h : Inlay d m f)
    {K : BUP U (fun _ => C)} {L : BUP U (fun _ => D)}
    (a : K.Matches (portSeries U d)) (b : L.Matches (portSeries U m))
    {x X Y} (hx : K.RawRep x X) (hy : L.RawRep (fun i => f.obj (x i)) Y) :
    b.quotePrice.Z Y = a.quotePrice.Z X ∧
    (a.quotePrice.Center X → b.quotePrice.Center Y) := by
  refine ⟨numeric a b hx hy continuous_id continuous_id (fun _ => h.z _), ?_⟩
  have ph : b.quotePrice.τ Y = a.quotePrice.τ X := by
    refine (b.quotePrice.phaseLaw _).unique (a.quotePrice.phaseLaw _) (fun p => ?_)
    rw [hx.r a, hy.r b]
    exact tendsto_nhds_unique (((b.bulk.mp hy.bulk).tendsto_r p).congr fun i => h.test (x i) p)
      ((a.bulk.mp hx.bulk).tendsto_r p)
  intro g
  constructor
  · rw [b.complete.regular.high_iff_ae, ph, ← a.complete.regular.high_iff_ae]
    exact g.1
  · rw [low_iff_ae, ph, ← low_iff_ae]
    exact g.2

public lemma projects_of_glaze {p : Port U P C} {q : Port U Q D} {f}
    (i : Inlay p.delay m f) (g : Glaze m q.delay) : p.Projects q f := by
  let K := BUP.ofSeries (portSeries U m)
  have a : K.Matches (portSeries U m) := BUP.matches_ofSeries _
  have v := pushes (U := U) i.moves
  have w := pushes (U := U) g.moves
  have step {F} (h : p.IsMap q f F) (X) :
      (q.price.Z (F.obj X)).re = (p.price.Z X).re ∧
        (p.price.Center X → q.price.Center (F.obj X)) := by
    obtain ⟨x,hx⟩ := p.matchesSeries.exists_rawRep X
    let y : K.pre.Obj := ⟨_,v.bulk hx.bulk⟩
    have hy := K.raw_ob y
    have hz : q.K.RawRep y.1 (F.obj X) :=
      ⟨w.bulk y.2, ⟨(h ⟨_,hx.bulk⟩ (w.bulk y.2)).some.symm ≪≫ F.mapIso hx.rep.some⟩⟩
    obtain ⟨r,s⟩ := i.passes p.matchesSeries a hx hy
    obtain ⟨u,t⟩ := g.passes a q.matchesSeries hy hz
    exact ⟨u.trans (congrArg Complex.re r), fun c => t (s c)⟩
  exact ⟨fun hx => w.bulk (v.bulk hx), fun _ n => w.neg (v.neg n),
    fun h X => (step h X).1, fun h X => (step h X).2⟩

end Probe
end OAI.NumberTheory.Langlands
