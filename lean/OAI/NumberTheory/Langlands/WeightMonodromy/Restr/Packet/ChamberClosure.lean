module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.HubAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber.Awning
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Meters
import OAI.NumberTheory.Langlands.PhaseFold
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.Score.JoinedScore

/-!
# Chambers at chart hubs

Derive the Hub law from the Chart resonance and projection API.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

open Thick Fold Real Chamber

section

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
  {A : Source s Ω D} {C : Chart A} {ν : Digits} {v : FinPlace P}
  {x y : StepProfile K.G}

private def paint (C : Chart A) (ν v) :
    Imprint K.G (Sb (A.ar.gen (C.row ν))) (0 : A.rooms v (C.row ν)) :=
  ⟨C.prism ν v, C.mark ν⟩

variable (hs : s.Law) (hc : C.Law) (hn : FitsCut D ν)
include hs hc hn

local notation "W" => rest D ν

private lemma size (hx : Admit r D x) (h : (r.phase v).cost x ≤ W) :
    rk (C.mark ν x) = x.mass :=
  (hc.rank hn hx).trans (hs.rk_mark h)

private lemma path {c} (hc' : C.Resonates ν v c) (hx : Admit r D x) (h : (r.phase v).cost x ≤ W) :
    Bridges c (s.ink.stroke W x) (C.stroke ν x) x.mass :=
  ⟨hs.ramp_mark h, hc.ramp hn hx v h, fun {_} _ => hc'.cue hx _⟩

private lemma apart (hx : Admit r D x) (hy : Admit r D y)
    (ha : (r.phase v).Apart x y) (h : (r.phase v).cost (x ⊔ y) ≤ W) :
    Clean (C.prism ν v) (C.mark ν x) (C.mark ν y) := by
  obtain ⟨c,hc'⟩ := hc.chord hn v
  have hL := (r.label_valid v).L_pos
  have h' := (path hs hc hn hc' hx (((r.phase v).cost_mono hL le_sup_left).trans h)).clean_of_join
    (path hs hc hn hc' hy (((r.phase v).cost_mono hL le_sup_right).trans h))
  simp only [Chart.stroke,Ink.stroke,StepProfile.scale_one] at h'
  exact h' (hs.clean_apart h ha) (by
    rw [← hc.join hn hx hy, ← hs.paint.join, hc.rank hn (hx.sup hy)])

private lemma away (hx : Admit r D x) {δ : Digits} (hd : 0 ≤ δ)
    (hq : δ v.p = 0) (h : (r.phase v).cost x + δ.total ≤ W) :
    Clean (C.prism ν v) (C.mark ν x) (C.digits ν δ) := by
  obtain ⟨c,hc'⟩ := hc.chord hn v
  have hf : FitsCut W δ :=
    ⟨hd,(le_add_of_nonneg_left ((r.phase v).cost_nonneg (r.label_valid v).L_pos x)).trans h⟩
  have hw : (r.phase v).cost x ≤ W :=
    (le_add_of_nonneg_right (δ.total_nonneg hd)).trans h
  have hb : Bridges c (fun t => s.desk.digits K r.anchor W (t • δ))
      (fun t => C.digits ν (t • δ)) (K.d * δ.total) :=
    ⟨(hs.meter hn.rest_nonneg).ramp_pack hf,(hc.meter hn).ramp_pack hf,fun {_} _ => hc'.digits hf _⟩
  have h' := (path hs hc hn hc' hx hw).clean_of_join hb
  simp only [one_smul,Chart.stroke,Ink.stroke,StepProfile.scale_one] at h'
  exact h' (hs.clean_away hd hq h) (hc.plus hn hx hd)

private lemma own {l b} (hx : Admit r D x) (hb : 0 ≤ b) (hf : (r.phase v).Full b x)
    (hl : x.Above l) (h : (r.phase v).cost x ≤ W) :
    let w := b * ((r.phase v).L / (r.phase v).e)
    Match (fun t => A.ar.sp v (C.mark ν (x.scale t)))
      (fun t => A.ar.sp v (C.digit ν v.p (t*w))) (w * exp l) := by
  intro w
  obtain ⟨c,hc'⟩ := hc.chord hn v
  have hw : w ∈ Set.Icc 0 W := by
    rw [show w = (r.phase v).cost x from (cost_full (r.label_valid v) hf).symm]
    exact ⟨(r.phase v).cost_nonneg (r.label_valid v).L_pos x,h⟩
  have hd : Bridges c (s.digitStroke W v.p w)
      (fun t => C.digit ν v.p (t*w)) (K.d * w) :=
    ⟨hs.ramp_digit hw.1 hw.2 _, (hc.meter hn).ramp _ hw, fun {_} _ => hc'.digit _ hw _⟩
  have hm := path hs hc hn hc' hx h
  have ht := mul_nonneg hw.1 (exp_pos l).le
  exact (needle_eq_iff _ hm.ramp' hd.ramp' ht).mp
    (hm.eq hd ht (hs.digit_needle hb hf hl h rfl hw.2))

omit hs hc hn

private lemma cost_anchor (p : Nat.Primes) : 0 ≤ logPrime p :=
  Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le)

variable {B l c : ℝ} {j : ℕ} (hD : B * logPrime r.anchor ≤ D)

include hD in
private lemma affordable (hx : Chamber.Fits (r.phase v) B x) : Admit r D x :=
  fun t g => (mul_le_mul_of_nonneg_right
    (hx.bound (r.label_valid v) t g) (cost_anchor _)).trans hD

include hs hc hn hD

private lemma good (hw : B * ((r.phase v).L / (r.phase v).e) ≤ W) :
    (paint C ν v).Good (r.phase v) B := by
  have bound {x} (hx : Chamber.Fits (r.phase v) B x) := (hx.cost_le (r.label_valid v)).trans hw
  refine {
    valid := r.label_valid v
    size := fun hx => size hs hc hn (affordable hD hx) (bound hx)
    join := fun h => hc.join hn (affordable hD (h.mono le_sup_left))
      (affordable hD (h.mono le_sup_right))
    apart := fun h ha => apart hs hc hn (affordable hD (h.mono le_sup_left))
      (affordable hD (h.mono le_sup_right)) ha (bound h) _
    match_lamp := ?_
    exists_lub := Score.exists_joined
  }
  intro l j b c x y hk hb
  have hx := fits hk.left hb
  have hy := fits hk.right hb
  obtain ⟨_,hch⟩ := hc.chord hn v
  exact (path hs hc hn hch (affordable hD hx) (bound hx)).eq
    (path hs hc hn hch (affordable hD hy) (bound hy))
    (mul_nonneg (mul_nonneg hk.left.nonneg hk.nonneg) (exp_pos _).le)
    (hs.cluster_needle hk (bound hx) (bound hy))

private lemma narrow (hw : B * ((r.phase v).L / (r.phase v).e) = W)
    (hk : (r.phase v).Cluster l j B c x y) (he : (r.phase v).Exact j c x y)
    (hx : (r.phase v).Full B x) (hy : (r.phase v).Full B y) :
    ((paint C ν v).wing x (B*c)).Overlap
      ((paint C ν v).wing y (B*c*exp (-(j*(r.phase v).L)))) 0 (B*c*x.cost) := by
  have hv := r.label_valid v
  have g := awning hs hw.le
  have ht := mul_nonneg hk.left.nonneg hk.nonneg
  obtain ⟨d,hd⟩ := hc.chord hn v
  apply transfer_overlap g (good hs hc hn hD hw.le) d
    (fun {_} ha {_} _ => hd.cue (affordable hD ha) _)
    (fits hk.left le_rfl) (fits hk.right le_rfl) ht (mul_nonneg ht (exp_pos _).le)
  · rw [mass_full hv hx, K.card_G, hw, (hs.meter hn.rest_nonneg).mass]
  · rw [mass_full hv hy, K.card_G, hw, (hs.meter hn.rest_nonneg).mass]
  · exact g.cluster hk le_rfl
  · exact hs.collision hk he ((cost_full hv hx).trans hw).le
      ((cost_full hv hy).trans hw).le _ _

private lemma wide (hf : A.ar.Flat) (hw : B * ((r.phase v).L / (r.phase v).e) ≤ W)
    (hk : (r.phase v).Cluster l j B c x y) (he : (r.phase v).Exact j c x y)
    (hx : (r.phase v).Full B x) (hy : (r.phase v).Full B y) :
    ((paint C ν v).wing x (B*c)).Overlap
      ((paint C ν v).wing y (B*c*exp (-(j*(r.phase v).L)))) 0 (B*c*x.cost) := by
  obtain ⟨q,hq⟩ := exists_ne v.p
  let b := B * ((r.phase v).L / (r.phase v).e)
  have hL := (r.label_valid v).L_pos
  have hb : 0 ≤ b := mul_nonneg hk.left.nonneg (by positivity)
  let δ : Digits := .single q (W - b)
  have hd : FitsCut W δ := .single _ (sub_nonneg.mpr hw) (sub_le_self _ hb)
  have hm := hn.add hd
  have hnm : ν ≤ ν + δ := le_add_of_nonneg_right hd.nonneg
  have hr : b = rest D (ν + δ) := by
    rw [rest_add,Digits.total_single,sub_sub_cancel]
  intro t ht H hH
  have clean : Clean (C.prism ν v) (C.mark ν (x.scale t))
      (A.ar.gen.map (C.proj ν (ν+δ))).ker := by
    rw [hc.proj_ker hn hm hnm, add_sub_cancel_left]
    refine away hs hc hn ((affordable hD (fits hk.left le_rfl)).scale ht.2)
      hd.nonneg (by simp [δ,hq]) ?_
    have hx' : (r.phase v).cost (x.scale t) ≤ b :=
      r.scale_fits v (cost_full (r.label_valid v) hx).le ht.2
    rw [Digits.total_single]
    exact (add_le_add_left hx' _).trans_eq (add_sub_cancel _ _)
  exact (area_le_push _ hf (A.rooms v (C.row (ν+δ))) _ clean
    (hc.proj_mark hn hm hnm _).le (hc.proj_mark hn hm hnm (y.scale (1-t))).le H).trans
    (narrow hs hc hm hD hr hk he hx hy t ht H hH)

end

public theorem hubAPI : HubAPI := by
  intro K P r s Ω D A L C ν h hc hn v
  refine {
    rk_mark := size h.law hc hn
    apart := fun hx hy ha he => (clean_iff _).mp (apart h.law hc hn hx hy ha he)
    away := fun hx _ hd hq he => (clean_iff _).mp (away h.law hc hn hx hd hq he)
    own := own h.law hc hn
    wedge := ⟨(paint C ν v).skin.bend, ?_⟩
  }
  intro B _ hD hw
  change (paint C ν v).skin.Good (r.phase v) B
  apply (good h.law hc hn hD hw).skin_good
  intro l j b c x y hk hb he hx hy
  refine wide h.law hc hn ?_ (h.tower.flat 0) ?_ hk he hx hy
  · exact (mul_le_mul_of_nonneg_right hb (cost_anchor _)).trans hD
  · have hL := (r.label_valid v).L_pos
    exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans hw

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
