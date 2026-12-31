module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Tubes
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.TubeTurn
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Flare
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Proxy
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Collar
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import OAI.NumberTheory.Langlands.BLine.HarmBasic

/-!
# Two-strip propagation theorem

We construct scalar tubes using continuous proxies for distances to each
root, exact above the cutoff exp(-b). The lower bound condition for the
tube (product greater than this cutoff) ensures all distances are above it.

This supplies the scalar input of TubeTurn and thus proves ShadeAPI.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open BLine Set Real
variable {p : Nat.Primes} {Λ : Type} {C : Crown p Λ}

private lemma factor_eq {s : Finset Λ} {f g : Λ → ℝ} {c}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1)
    (hc : ∀ i ∈ s, Cap c (f i) (g i)) (hp : c < ∏ i ∈ s, f i) :
    ∀ i ∈ s, f i = g i := by
  classical
  intro i hi
  apply (hc i hi).eq
  rw [←s.mul_prod_erase f hi] at hp
  exact hp.trans_le (mul_le_of_le_one_right (h0 i hi)
    (Finset.prod_le_one₀ (fun j hj => h0 j (Finset.mem_of_mem_erase hj))
      (fun j hj => h1 j (Finset.mem_of_mem_erase hj))))

private def zone (f : Paper p → ℝ) (a b : ℝ) :=
  {x : Paper p | x 0 < 1} ∩ f ⁻¹' Ioo (exp (-b)) (exp (-a))

variable {a b : ℝ} {f : Paper p → ℝ}

private lemma open_zone (hf : Continuous f) : IsOpen (zone f a b) :=
  (isOpen_lt (continuous_eval 0) continuous_const).inter (isOpen_Ioo.preimage hf)

private lemma zone_collar (hf : Continuous f) (h0 : pt 0 ∈ zone f a b)
    {s : Ground p → ℝ} (hs : ∀ z, pt z ∈ zone f a b → f (pt z) = exp (-s z))
    {r} (hr : r < 1) (hb : ∀ z, pt z ∈ zone f a b → ‖z‖ ≤ r) :
    Collar (zone f a b) s a b := by
  intro g u v hg hau hvb h
  have hc : IsClosed (f ⁻¹' Icc (exp (-v)) (exp (-u))) := isClosed_Icc.preimage hf
  refine collar (open_zone hf) ((compact_eval_le 0 r).inter_right hc) ?_ h0 hg ?_
  · rintro x ⟨hx,hv,hu⟩
    exact ⟨lt_of_le_of_lt hx hr,(exp_lt_exp.mpr (neg_lt_neg hvb)).trans_le hv,
      hu.trans_lt (exp_lt_exp.mpr (neg_lt_neg hau))⟩
  intro z hz hp
  have hn := mt (h z hz) hp.not_ge
  push Not at hn
  refine ⟨?_,?_⟩
  · simpa using hb z hz
  simpa [hs z hz] using And.intro hn.2.le hn.1.le

theorem tubes (C : Crown p Λ) : Tubes C where
  flares := Crown.flare
  lift {a b w F} hw ha hws hf := by
    have hc : exp (-b) ≤ 1 :=
      exp_le_one_iff.mpr (neg_nonpos.mpr ((ha.trans hws.1).trans hws.2).le)
    let x (z : Ground p) := F.eval z.sharp
    have hx0 : x 0 = w.x := by simp [x,hf.center]
    choose d hd hcap using fun i => proxy_dist F (C.root i) (exp_pos (-b))
    let f (y : Paper p) := ∏ i ∈ C.tips, d i y
    have hcont : Continuous f := (Magnitude.prod _ fun i _ => hd i).cont
    let U := zone f a b
    have ho : IsOpen U := open_zone hcont
    have h0 : pt 0 ∈ U := by
      have hr : C.radius (x 0) ∈ Ioo (exp (-b)) (exp (-a)) := by
        rw [hx0,hw.center.radius_eq]
        exact ⟨exp_lt_exp.mpr (neg_lt_neg hws.2),exp_lt_exp.mpr (neg_lt_neg hws.1)⟩
      have he : C.radius (x 0) = f (pt 0) :=
        Finset.prod_congr rfl (factor_eq (fun _ _ => dist_nonneg)
          (fun i hi => (Crown.dist_lt (by rw [hx0]; exact hw.center.small) hi).le)
          (fun i _ => hcap i 0 (by simp)) hr.1)
      rw [he] at hr
      exact ⟨by simp,hr⟩
    have hu z (hz : pt z ∈ U) : ‖z‖ < 1 := by simpa using hz.1
    have hs z (hz : pt z ∈ U) : ‖x z‖ < 1 := hf.eval_small (by simpa using (hu z hz).le)
    have he z (hz : pt z ∈ U) : ∀ i ∈ C.tips, d i (pt z) = dist (x z) (C.root i) := by
      have hp i := (hcap i z (hu z hz).le).symm
      exact factor_eq (fun i _ => (hd i).nonneg _)
        (fun i hi => (hp i).le hc (Crown.dist_lt (hs z hz) hi).le)
        (fun i _ => hp i) hz.2.1
    have hr z (hz : pt z ∈ U) : f (pt z) = C.radius (x z) :=
      Finset.prod_congr rfl (he z hz)
    have hp y (hy : y ∈ U) : 0 < f y := (exp_pos _).trans hy.2.1
    have hat z (hz : pt z ∈ U) : C.At (x z) :=
      Crown.at_of_pos (hs z hz) ((hp _ hz).trans_eq (hr z hz))
    have hl z (hz : pt z ∈ U) : f (pt z) = exp (-C.span (x z)) :=
      (hr z hz).trans (hat z hz).radius_eq
    obtain ⟨m,hm,hm0,ht⟩ := lift_path (fun z hz => (hu z hz).le) hf.small hw.root
      (hf.center.trans hw.theta.symm)
    refine ⟨U,fun z => ⟨x z, m z⟩,⟨ho,h0,hu,fun z hz => ⟨hat z hz,hm.root hz,ht z hz⟩,
      hm,?_,?_,?_⟩,by dsimp only; rw [hx0,hm0],fun _ => rfl⟩
    · intro i y hy
      change HarmAt y (fun z => C.depths (x z) i)
      by_cases hi : i ∈ C.tips
      · have hn : d i y ≠ 0 := Finset.prod_ne_zero_iff.mp (hp y hy).ne' i hi
        apply ((hd i).harm hn).neg.congr
        filter_upwards [y.tendsto_pt_cn (ho.mem_nhds hy)] with z hz
        rw [he z hz i hi,Crown.depths_eq hi]
      simpa only [Crown.depths,ite_eq_right hi] using (harmAt_const (x := y) 0)
    · intro z hz
      simpa [hl z hz] using And.intro hz.2.2 hz.2.1
    · obtain ⟨r,hr',hout⟩ := hf.outer
      refine zone_collar hcont h0 hl hr' ?_
      intro z hz
      by_contra! hn
      exact hz.2.2.not_ge ((hout z.sharp (by rw [Tilt.norm_sharp]; exact ⟨hn,hu z hz⟩)).trans_eq
        (hr z hz).symm)

theorem shade : ShadeAPI where
  shield := (tubes _).shield

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
