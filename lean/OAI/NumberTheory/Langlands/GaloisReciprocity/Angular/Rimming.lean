module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Raster
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rim.Law
import OAI.NumberTheory.Langlands.GaloisReciprocity.AgeDepth
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PixelCrop
import OAI.NumberTheory.Langlands.GaloisReciprocity.AgeOps
import OAI.Analysis.Langlands.Growth.Tropical
import OAI.Analysis.Langlands.Growth.Tactic

import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.FeeClip

/-!
# Winding law for angular synthesis
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

open ArithmeticGeometry.Langlands

open Tiles EN Real

lemma log_card_maskTape (N d J : ℕ) [NeZero N] :
    log (Nat.card (MaskTape N d J)) = 2 * d * (J * log N) := by
  change log (Nat.card (W N d J)) = _
  simp [Nat.card_eq_fintype_card, W, card_tint, log_pow]
  ring

lemma nontrivial_maskTape {c : Tempo} (p : c.Plan) (h : 0 < c.T) (hd : 0 < c.d) :
    1 < Nat.card (MaskTape p.N c.d p.J) := by
  have hN : 0 < log p.N := h.trans_le (by simpa using p.ok.large)
  have hJ := p.ok.nonempty
  by_contra! hc
  have he := log_card_maskTape p.N c.d p.J
  exact (he.trans_gt (by positivity)).not_ge (log_nonpos (by positivity) (by exact_mod_cast hc))

variable {c : Tempo} {K : Sky} {S : Static} {F : Surface K S} {C : Climate S}
variable {f : Frame c K} {p : c.Plan} {w : f.Paint p} {s : Side} {b : Band}

private noncomputable def temp (A : Alphabet) : ℝ := (√(log (Nat.card A)))⁻¹

private noncomputable def normMask (C : Climate S) (w : f.Paint p)
    (s : Side) (b : Band) (i : f.Pane s b) :=
  C.tag ((w.packet s b i).graph (J := p.J)) (temp (MaskTape p.N c.d p.J))

private lemma rescale (hF : F.SlotLaw) (hC : C.Valid) (hd : 0 < c.d) {price : ℝ → ℝ}
    (h : Windable (F.fee _) ((f.pix s b).paint F (normMask C w s b)) price)
    (hle : ∀ r : ℝ, 1 ≤ r → √(2*c.d) * price (√(2*c.d)*r) ≤ b.cost s c.m r) :
    w.Wind F C s b := by
  have hd' : 1 ≤ √(2*c.d) := by
    apply one_le_sqrt.mpr
    exact_mod_cast (by omega : 1 ≤ 2*c.d)
  have hu : √(2*c.d) * temp (MaskTape p.N c.d p.J) = p.u := by
    rw [temp, log_card_maskTape, Tempo.Plan.u, sqrt_mul (show 0 ≤ (2:ℝ)*c.d by positivity), mul_inv,
      mul_inv_cancel_left₀ (by positivity), one_div]
  have h := (h.scale hd').mono (q := fun r ↦ b.cost s c.m r) hle
  simpa only [← Pixel.paint_scale _ hF, normMask, hC.scale_tag _ _ (zero_le_one.trans hd'), hu]
    using! h

open _root_.MeasureTheory ArithmeticIntersections _root_.Filter

variable {H : GField} {proj : K.G →ₜ* H.G}

@[expose] noncomputable def rimLabel (s : Side) (proj : K.G →ₜ* H.G) (g : K.G) : H.G :=
  Rim.label s proj (1,g)

private noncomputable def interval (s : Side) {b : Band} (hb : b.Good) : FBand (1/10) :=
  match s with
  | .low => ⟨b.t, b.t + b.w, by linarith [hb.wp], by linarith [hb.ws]⟩
  | .high => ⟨-(b.t + b.w), -b.t, by linarith [hb.wp], by linarith [hb.ws]⟩

variable {G : GField} {D : Set H.G}

private lemma flat (r : Ribbon K) (hb : b.Good) (he : r.carrier = rimLabel s proj ⁻¹' D) :
    Rim.Flat (r.slot s b) s proj D (interval s hb) (r.D.factor * b.m / b.w) := by
  classical
  have ae (t : ℝ) : ∀ᵐ z ∂K.κ, z.1.toAdd ≠ t := by
    have hp : MeasurePreserving (fun z ↦ z.1.toAdd) K.κ (volume (α := ℝ)) :=
      TimeGroup.preserving_toAdd.comp measurePreserving_fst
    exact hp.quasiMeasurePreserving.ae (show ∀ᵐ a, a ≠ t from by simp [ae_iff])
  filter_upwards [ae (-b.t), ae (-(b.t + b.w))]
    with z hl hr
  rw [Profile.pull_apply]
  cases s <;>
    simp only [Rim.sight, Profile.adjoint_apply, Ribbon.slot, Profile.weight_apply,
      Band.coeff, Profile.colored, Profile.bar, Profile.strip, Set.indicator,
      Ribbon.mem_support_iff, Band.times, he, Set.mem_preimage, interval]
  · rw [zero_mul, exp_zero, one_mul]
    exact if_congr Iff.rfl rfl rfl
  · rw [TimeGroup.scale, ← mul_assoc, ← exp_add, neg_one_mul, add_neg_cancel, exp_zero, one_mul]
    simp only [rimLabel, Rim.label, Prod.fst_inv, Prod.snd_inv, map_inv, inv_inv]
    have ht : -z.1.toAdd ∈ Set.Ioc b.t (b.t + b.w) ↔
        z.1.toAdd ∈ Set.Ioc (-(b.t + b.w)) (-b.t) := by
      simp only [Set.mem_Ioc]
      grind
    exact if_congr (and_congr ht Iff.rfl) rfl rfl

private lemma displays {A : Alphabet} (hF : F.SlotLaw)
    {X : Shape K} (px : Pixel X) (table : H.G → S.Flag A)
    (y : px.pane → S.Flag A)
    (he : ∀ g ∈ D, ∀ i (z : K.Z), rimLabel s proj z.2 = g →
      (px.shape i).thick z ≠ 0 → y i = table g) :
    Rim.Displays F s proj D table (px.paint F y) := by
  intro g hg Y m hl
  rw [Surface.res, px.crop_paint hF, ← (px.crop m.starts).paint_const hF]
  apply Pixel.paint_congr _ hF
  intro i hi
  let Z := (px.crop m.starts).shape i
  have hz : ∃ᵐ z ∂K.κ, 0 < Z.thick z := by
    intro hz
    apply hi.ne'
    apply (Z.side.mass_eq_zero_iff _).mpr
    filter_upwards [hz] with z hz
    exact le_antisymm (not_lt.mp hz) (Z.thick.nonneg_apply z)
  obtain ⟨z, hn, hl⟩ := (hz.and_eventually hl).exists
  simp only [Z] at hn
  exact he _ hg _ z (by cases s <;> exact hl (lt_min_iff.mp hn).1.ne') (lt_min_iff.mp hn).2.ne'

private lemma fee {v : ℝ} (hv : v ≤ c.m) (hm : 10^30 ≤ c.m) (hd : 0 < c.d)
    (hd' : c.d ≤ c.m) (hb : b.Good) (s : Side) (R : ℝ) (hR : 1 ≤ R) :
    √(2*c.d) *
      Rim.budget (interval s hb) (f.ribbon.D.factor * b.m / b.w)
        (√(2*c.d)*R)⁻¹ 2 v ≤ b.cost s c.m R := by
  let I := interval s hb
  have il : I.len = b.w := by cases s <;> simp [I, interval, FBand.len]
  have vp : I.lower * b.m^2 ≤ b.vol s := by
    cases s <;> simp only [I, interval, FBand.lower, Band.vol, Band.other]
    · exact le_of_eq (by ring)
    calc
      _ ≤ exp (-b.t) * b.m ^ 2 := by gcongr; linarith [hb.wp]
      _ = _ := by ring
  let B := (1+R)/b.w
  have hi : (c.m : ℝ)^10 * B^10 ≤ B^c.m := by
    growth [hR,hb.wp,hb.ws,hm]
  rw [Rim.budget, il, Band.cost]
  have hlo : 1 ≤ 2/b.w := (le_div_iff₀ hb.wp).mpr (by linarith [hb.ws])
  tropical [hR, hb.wp, hb.ws, hm, hb.mp, hv, hd, hd', hi,
    f.ribbon.D.ge, f.ribbon.D.le, hb.vol_pos s, vp, I.lower_pos,
    log_nonneg hlo, log_le_self (zero_le_one.trans hlo)]

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Pay for angular winding from a surface winding law. The required Galois
reading property (`Raster`) uses `rimLabel`: projection in low bands,
inverse projection in high bands. -/
lemma Frame.Paint.wind_of_rim
    {N : Rim.Mic S} {v : ℝ} {ρ : ZpMatRep ℓ (AbsGal ℚ) ι} {k : ℕ}
    (hF : F.SlotLaw) (hC : C.Valid)
    (hN : ∀ {A B : Alphabet} (a : Piece A B), N.mark a = C.tag a.port (√(log (Nat.card B)))⁻¹)
    (hlaw : Rim.Law F N ρ G proj v)
    (hproj : Function.Surjective proj)
    (hcos : Winding.Coset G H D)
    (hr : f.ribbon.carrier = rimLabel s proj ⁻¹' D)
    (hk : 0 < k) (hdiv : p.N ∣ ℓ^k)
    (hraster : w.Raster s b ρ k H (rimLabel s proj))
    (hv : v ≤ c.m) (hm : 10^30 ≤ c.m) (hd : 0 < c.d) (hd' : c.d ≤ c.m)
    (hT : 0 < c.T) (hb : b.Good) (hx : (f.X s b).Regular) :
    w.Wind F C s b := by
  apply rescale hF hC hd (price := fun R ↦ Rim.budget (interval s hb)
    (f.ribbon.D.factor * b.m / b.w) R⁻¹ 2 v) _ (fee hv hm hd hd' hb s)
  have hc : Continuous (rimLabel s proj) := by
    cases s
    · exact proj.continuous
    · exact proj.continuous.inv
  have hs : Function.Surjective (rimLabel s proj) := by
    cases s
    · exact hproj
    · exact inv_surjective.comp hproj
  obtain ⟨a, ha, he⟩ := hraster.isReading (C := D) hc (by rw [hr, Set.image_preimage_eq _ hs]) hb
  let E := maskALab p.N c.d p.J
  have hdsp : Rim.Displays F s proj D (fun g ↦ N.mark (a g))
      ((f.pix s b).paint F (normMask C w s b)) := by
    apply displays hF
    intro g hg i z hz hit
    rw [hN, he _ hg _ _ hz hit]
    rfl
  have ann (x : E) : ℓ^k • x = 0 := by
    obtain ⟨n, hn⟩ := hdiv
    rw [hn, mul_comm, mul_smul, maskALab_annihilate, smul_zero]
  have nt : 1 < Nat.card E := nontrivial_maskTape p hT hd
  have two : log (Nat.card (E.prod E)) / log (Nat.card E) = 2 := by
    have hp : 0 < log (Nat.card E) := log_pos (by exact_mod_cast nt)
    rw [show Nat.card (E.prod E) = Nat.card E ^ 2 from (Nat.card_prod E E).trans (sq _).symm,
      Nat.cast_pow, log_pow, mul_div_cancel_right₀ _ hp.ne']
    norm_num
  intro R hR
  have hj : 0 < R⁻¹ := inv_pos.mpr (one_pos.trans_le hR)
  refine ⟨(F.age _).scale R⁻¹, ((hF.isAge _).inRange.scale hj.le).mono (by simp)
    (by simpa using hj.le), ?_⟩
  intro T hT
  rw [Rack.run_scale, hF.run_age, add_comm, ← two]
  exact hlaw.bound s hx hcos _ ((interval s hb).len_le.trans (by norm_num))
    (div_pos (mul_pos f.ribbon.D.pos hb.mp) hb.wp) (flat _ hb hr)
    k hk (E.prod E) E a (fun x ↦ Prod.ext (ann _) (ann _)) ann nt ha hdsp hj hT

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
