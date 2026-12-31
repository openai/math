module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Playback
public import OAI.NumberTheory.Langlands.MotionArtin
public import OAI.NumberTheory.Langlands.MotionEval.Anchor
import OAI.NumberTheory.Langlands.PointRestrict

/-!
# Twisting donors and their cut realizations

Motion conjugation carries a donor's arithmetic place and its Frobenius.
It does *not* a priori carry all associated realizations on local
categories to realizations at the new arithmetic evaluation.
Here we produce aliases at conjugate donors, still over the original
local category. Precompose the static and moving realizations by the
motion; this preserves samples because Frobenius changed by conjugation;
preserves wire domains since the level uses a **normal** closure;
and transports Playback data (including the residual product realization).
Higher applications must still check coefficients read at the right scope
and that the alias is allowed in mixing forecasts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Twirl

open CategoryTheory.Langlands

open FundamentalCurve

section

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

/-- Rotation of the evaluation at the same prime. -/
structure Twist (d : Donor T.K) (k : T.Z) where
  ω : MotionEval T.K d.p
  stab' : MotionEval.stab ω = d.ω.stab.map (MulAut.conj k)
  sector' (F : GField) : B.sector d.p ω F =
    GalCompact.artin T.K F k.2 • B.sector d.p d.eval F

namespace Twist

variable {d : Donor T.K} {k : T.Z} (t : Twist d k)

/-- Donor at the rotated evaluation, with conjugated Frobenius lift. -/
def donor : Donor T.K where
  p := d.p
  ω := t.ω
  F := k * d.F * k⁻¹
  time := by simpa using d.time
  mem := by
    rw [t.stab']
    exact ⟨d.F, d.mem, rfl⟩
  cyclo x n hx := by
    simp only [map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
    rw [d.cyclo _ n, AlgEquiv.apply_symm_apply]
    rw [← map_pow, hx, map_one]

lemma stab : t.donor.ω.stab = d.ω.stab.map (MulAut.conj k) := t.stab'

lemma sector (F : GField) :
    B.sector t.donor.p t.donor.eval F =
      GalCompact.artin T.K F k.2 • B.sector d.p d.eval F :=
  t.sector' F

end Twist
end

lemma gfield_smul {K : Type} [Group K] [TopologicalSpace K]
    [GalCompact K] [Stabilizers K]
    (x : PlacePt K) (k : TimeGroup K) (F : GField) :
    (k • x).place F.base = GalCompact.artin K F k.2 • x.place F.base := by
  apply Place.ext
  intro a
  rw [Place.abv_smul]
  obtain ⟨a, rfl⟩ := (GalCompact.artin K F k.2).surjective a
  rw [AlgEquiv.symm_apply_apply, ← PlacePt.abv_emb, ← PlacePt.abv_emb,
    LField.base_emb, GalCompact.artin_apply, GField.emb_proj]
  exact x.abv_smul k (F.emb a)

/-- Twists exist: simply rotate the anchored compact point. -/
lemma nonempty_twist [HaveStabCompat] {B : Base} [B.Valid]
    {T : Tower B} [T.Valid] (d : Donor T.K) (k : T.Z) :
    Nonempty (Twist d k) := by
  obtain ⟨ω, e⟩ := MotionEval.anchored <|
    (d.ω.anchor.rational_smul k).trans (MotionEval.rational_anchor d.ω)
  refine ⟨ω, ?_, fun F => Place.finite.inj ?_⟩
  · rw [MotionEval.stab_anchor, e, MotionEval.stab_anchor]
    exact MulAction.stabilizer_smul_eq_stabilizer_map_conj k d.ω.anchor
  · rw [← Place.smul_finite]
    exact (MotionEval.anchor_sector ω F).symm.trans (by
      rw [e, gfield_smul, MotionEval.anchor_sector])

open ArithmeticShtukas WireSys

section Trial

variable {C : Ac.{0}} {V W : C → Type} (g : ∀ {X}, V X → W X)

private lemma trial_relabel {X} (t : PPTrial V ℝ X) :
    ∃ u : PPTrial W ℝ X, ∀ (S : RawPP C)
      (y : ∀ {X}, W X → S.pred X) (m : ∀ {X}, ℝ → S.pred X),
      t.read (fun x => y (g x)) m = u.read y m := by
  induction t with
  | var x =>
    cases x with
    | inl x => exact ⟨.var (.inl (g x)), fun _ _ _ => rfl⟩
    | inr r => exact ⟨.var (.inr r), fun _ _ _ => rfl⟩
  | top => exact ⟨.top, fun _ _ _ => rfl⟩
  | bot => exact ⟨.bot, fun _ _ _ => rfl⟩
  | sup _ _ hx hy =>
    obtain ⟨x,hx⟩ := hx
    obtain ⟨y,hy⟩ := hy
    exact ⟨.sup x y, fun _ _ _ => congrArg₂ _ (hx ..) (hy ..)⟩
  | inf _ _ hx hy =>
    obtain ⟨x,hx⟩ := hx
    obtain ⟨y,hy⟩ := hy
    exact ⟨.inf x y, fun _ _ _ => congrArg₂ _ (hx ..) (hy ..)⟩
  | map f _ hx =>
    obtain ⟨x,hx⟩ := hx
    exact ⟨.map f x, fun _ _ _ => congrArg _ (hx ..)⟩
  | pre f _ hx =>
    obtain ⟨x,hx⟩ := hx
    exact ⟨.pre f x, fun _ _ _ => congrArg _ (hx ..)⟩

end Trial

section Film

open Cyc
open scoped Ac

variable {N : Ac.{0}} [Tensor N]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable {S R : WireSys N} {F : TFun N (FB C)} {p : ℕ} [Fact p.Prime]
variable (f : Film p S F) (e : R.Emb S)

/-- Precompose the disk interpolation with a wire embedding. -/
def preFilm : Film p R F where
  view z := (f.view z).comp e

lemma preFilm_law (h : f.Law) : (preFilm f e).Law := by
  intro X z z' hz hz' d t
  obtain ⟨u,hu⟩ := trial_relabel (fun x => e x) t
  have htrial (z) : (preFilm f e).trial z d t = f.trial z d u :=
    hu (F.toAF.seq (win (d * v z))).rankPP.toRawPP
      (fun x => f.cut z _ x)
      (fun r => (tau (r * v z) _).range)
  rw [htrial, htrial]
  exact h hz hz' _ _

lemma preFilm_warm (h : f.Warm) : (preFilm f e).Warm where
  cont x := h.cont (e x)
  wpsh x y := h.wpsh (e x) y
  sustain x y := h.sustain (e x) y

variable {X} (x : R.pred X)

lemma preFilm_genCut (z) : (preFilm f e).genCut z x = f.genCut z (e x) := rfl

lemma preFilm_jump : (preFilm f e).Jump x ↔ f.Jump (e x) := Iff.rfl

end Film

section Echo

open _root_.Filter
variable {C : Ac} [Tensor C] {R S T : WireSys C} {I : Type*} {l : Filter I}

def preEcho (e : S.Echo T l) (g : R.Emb S) : R.Echo T l where
  cut X := {
    rep := fun x => e.rep (g x)
    bot := by rw [g.app_bot]; exact (e.cut X).bot
    top := by rw [g.app_top]; exact (e.cut X).top
    inf x y := by rw [g.app_inf]; exact (e.cut X).inf ..
    sup x y := by rw [g.app_sup]; exact (e.cut X).sup ..
    rank x := by rw [← g.rk_app x]; exact (e.cut X).rank ..
  }
  map f p := by simp only [g.app_map]; exact e.map ..
  pre f p := by simp only [g.app_pre]; exact e.pre ..
  cyl Y _ p := by simp only [g.app_cyl]; exact e.cyl ..

end Echo

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {d : Donor T.K}

namespace Twist

variable {k : T.Z} (t : Twist d k)

/-- Rotating the stabilization test at elements of the compact subgroup. -/
lemma stab_one (x : T.K) :
    (1, x) ∈ t.donor.ω.stab ↔ (1, k.2⁻¹ * x * k.2) ∈ d.ω.stab := by
  rw [t.stab]
  have e : (1,x) = MulAut.conj k (1, k.2⁻¹ * x * k.2) :=
    Prod.ext (by simp) (by simp [mul_assoc])
  rw [e]
  exact Subgroup.mem_map_iff_mem (MulAut.conj k).injective

lemma good : t.donor.good = d.good := by
  apply le_antisymm
  · refine t.donor.good_le d.good_closed fun x hx => ?_
    rw [t.stab_one] at hx
    simpa [mul_assoc] using
      (inferInstance : d.good.Normal).conj_mem _ (d.mem_good hx) k.2
  · refine d.good_le t.donor.good_closed fun x hx => ?_
    have hx' : k.2 * x * k.2⁻¹ ∈ t.donor.good :=
      t.donor.mem_good (by rw [t.stab_one]; simpa [mul_assoc])
    simpa [mul_assoc] using
      (inferInstance : t.donor.good.Normal).conj_mem' _ hx' k.2

lemma joined : t.donor.joined = d.joined := by
  unfold Donor.joined
  rw [t.good]
  rfl

/-- Re-label a wire for comparison with the original performance. -/
def relabel : (T.atLevel t.donor.joined).sys.Emb (T.atLevel d.joined).sys :=
  ((T.atLevelAct d.joined).act k).comp <|
    Sub.inclusion (T.atLevel_anti t.joined.ge)

lemma incl_relabel {X} (x : (T.atLevel t.donor.joined).sys.pred X) :
    (T.atLevel d.joined).incl (t.relabel x) =
      T.D.action.act k ((T.atLevel t.donor.joined).incl x) := by
  rw [relabel, Emb.comp_app, T.incl_atLevelAct, Sub.incl_inclusion]

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable {V : TFun B.R.N (FB C)}

/-- Transport the performance by precomposition. -/
def cantata (f : Cantata d V) : Cantata t.donor V :=
  preFilm f t.relabel

lemma genCut (f : Cantata d V) (z) {X} (x : (T.atLevel t.donor.joined).sys.pred X) :
    (t.cantata f).genCut z x = f.genCut z (t.relabel x) :=
  preFilm_genCut f t.relabel x z

lemma view (f : Cantata d V) (z) : (t.cantata f).view z = (f.view z).comp t.relabel := rfl

lemma chorus {s : Still T.D.sub.sys V} {f : Cantata d V} (h : Chorus d s f) :
    Chorus t.donor (s.comp (T.D.action.act k)) (t.cantata f) where
  law := preFilm_law f t.relabel h.law
  warm := preFilm_warm f t.relabel h.warm
  sample i x := by
    rw [t.genCut]
    change f.genCut (Cyc.base d.p i) (t.relabel x) = s.genCut (T.D.action.act k
      (T.D.action.act ((k * d.F * k⁻¹) ^ i) ((T.atLevel t.donor.joined).incl x)))
    rw [h.sample, t.incl_relabel, ← T.D.action.act_mul_app, conj_zpow,
      ← T.D.action.act_mul_app, inv_mul_cancel_right]
  spin {X z} hz g hg x := by
    rw [t.genCut, t.genCut]
    change f.genCut (Cyc.pow (d.chi g) z) (t.relabel x) =
      f.genCut z (t.relabel ((T.atLevelAct t.donor.joined).act (1, g⁻¹) x))
    have e : d.chi g = d.chi (k.2⁻¹ * g * k.2) := by
      rw [map_mul, map_mul, map_inv, mul_comm (_⁻¹), inv_mul_cancel_right]
    rw [t.good] at hg
    rw [e, h.spin hz _ ((inferInstance : d.good.Normal).conj_mem' _ hg _)]
    apply congrArg (f.genCut z)
    apply (T.atLevel d.joined).incl.injective
    have he : k * (1, (k.2⁻¹ * g * k.2)⁻¹) = (1, g⁻¹) * k :=
      Prod.ext (by simp) (by simp [mul_assoc])
    rw [T.incl_atLevelAct, t.incl_relabel, t.incl_relabel, T.incl_atLevelAct,
      ← T.D.action.act_mul_app, ← T.D.action.act_mul_app, he]
  jump x hx := by
    refine (preFilm_jump f t.relabel x).mpr ?_
    apply h.jump
    rw [t.good] at hx
    rw [t.incl_relabel]
    exact T.atLevel_stable _ _ hx

end Twist

section
variable [T.ProductLaws] {L : T.Lock}
open _root_.Filter

/-- Conjugate the recording. The two-wire-axis witness is pulled back
diagonally along the motion. -/
def recording (k : T.Z) {D : WireSys B.R.N} {p : ℕ} [Fact p.Prime]
    (r : Recording L D p) : Recording L D p where
  F := k * r.F * k⁻¹
  pos := by simpa using r.pos
  still := r.still.comp (L.shift k)
  swing z := (r.swing z).comp (L.shift k)
  duo := preEcho r.duo (L.act (fun _ => k))
  sample i _ x := by
    rw [Emb.comp_app, r.sample, Emb.comp_app, conj_zpow,
      ← L.unaryAct.act_mul_app, ← L.unaryAct.act_mul_app, inv_mul_cancel_right]
  quiet x := by
    change ∀ᶠ z in residual _, r.duo.rep (L.act (fun _ => k) (L.axis false x)) z = _
    rw [L.act_axis]
    exact r.quiet _
  loud x := by
    change ∀ᶠ z in residual _, r.duo.rep (L.act (fun _ => k) (L.axis true x)) z = _
    rw [L.act_axis]
    exact r.loud _

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
variable {V : TFun B.R.N (FB C)} {s : Still T.D.sub.sys V} {f : Cantata d V}

open Recording

omit [T.ProductLaws] [GenericKit] in
lemma window_comp {k : T.Z} (t : Twist d k) (h : d.good ≤ L.H)
    (h' : t.donor.good ≤ L.H) :
    (window h).comp (L.shift k) =
      t.relabel.comp (window h') := by
  ext X x
  apply (T.atLevel d.joined).incl.injective
  rw [Emb.comp_app, Emb.comp_app, t.incl_relabel]
  rw [window, window, Sub.incl_inclusion, Sub.incl_inclusion]
  exact L.incl_shift ..

omit [GenericKit] in
private lemma comp_square {U D S S' : WireSys B.R.N} {w : U.Emb S} {w' : U.Emb S'}
    {i : U.Emb U} {j : S'.Emb S} {r : U.Emb D} {v : S.Emb D} {v' : S'.Emb D}
    (hr : r = v.comp w) (hv : v' = v.comp j) (hw : w.comp i = j.comp w') :
    r.comp i = v'.comp w' := by
  rw [hr, Emb.comp_assoc, hw, hv, Emb.comp_assoc]

lemma Twist.plays {k : T.Z} (t : Twist d k) {r : Recording L (V.seq (genT C)).wireSys d.p}
    (h : r.Plays s f) :
    (recording k r).Plays (s.comp (T.D.action.act k)) (t.cantata f) where
  good := t.good ▸ h.good
  F := congrArg (fun z => k * z * k⁻¹) h.F
  still := by
    refine (congrArg (·.comp (L.shift k)) h.still).trans ?_
    ext X x
    simp only [Emb.comp_app, L.incl_shift]
  swing z := comp_square (h.swing z) (t.view f z) (window_comp t h.good _)
end

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Twirl
