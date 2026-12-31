module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Permit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Readable

/-!
# Securities for all local basins
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open Annuli
open scoped Classical
variable {p : Nat.Primes} {F : GField}
open basin
variable {I Z : Type}
open Probe
variable {S : OpenSubgroup (AbsGal ℚ)}
open ArithmeticGeometry.Langlands.Marker
variable {ι W : Type} [Fintype ι] [AddCommGroup W] [Finite W]

/-- Solvent settings at a prime. -/
def Solvent (p : Nat.Primes) (m : Modulation S) (π : S → ℝ) (tag : S → Tag ι W)
    (t : Clock) (F : GField) (A : ℝ) : Prop :=
  ∃ d e, 0 ≤ d ∧ 0 ≤ e ∧
    (∀ g, m.portion p g + d + 3*e ≤ π g / logPrime p) ∧
    Permit p m tag t (shore F p) A d e

lemma ratio_le {l : ℝ} (hp : 0 < l) : ratio l ≤ Real.exp l := by
  rw [ratio, div_le_iff₀ hp]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-l)) (Real.exp_pos l).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  linarith

lemma thin (F : GField) (p : Nat.Primes) {σ : ℝ} (hs : 0 < σ) (b : ℝ) :
    ∃ C, 0 < C ∧ b < C ∧ ∀ {l}, 0 < l → l ≤ C⁻¹ →
      l ≤ logPrime p ∧ grain F l ≤ 1 ∧ ratio l - 1 ∈ Set.Icc 0 σ := by
  let x := min 1 (min (logPrime p) (Real.log (1+σ)))
  have hx : 0 < x := lt_min zero_lt_one (lt_min (logP_pos p) (Real.log_pos (by linarith)))
  obtain ⟨C,h⟩ := exists_gt (max b x⁻¹)


  obtain ⟨hb,hc⟩ := max_lt_iff.mp h
  have ix := inv_pos.mpr hx
  refine ⟨C,ix.trans hc,hb,?_⟩
  intro l hl he
  have h' : l ≤ x := he.trans (by
    simpa [one_div] using (one_div_le_one_div_of_le ix hc.le))
  obtain ⟨h1,h2⟩ := le_min_iff.mp h'
  obtain ⟨hp,hlog⟩ := le_min_iff.mp h2
  refine ⟨hp,?_,sub_nonneg.mpr (ratio_ge hl),?_⟩
  · have hd : 1 ≤ (F.d:ℝ) := by exact_mod_cast F.d_pos
    exact (div_le_one (by linarith)).mpr (h1.trans hd)
  · have h := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (by linarith : 0 < 1+σ)] at h
    linarith [ratio_le hl]

variable {m : Modulation S} {π : Nat.Primes → S → ℝ} {tag : S → Tag ι W}
    {t : Clock} {A : ℝ}

lemma checkout (hm : m.Basic) (ha : Range m A)
    (hu : ∀ g, (tag g).Unit) (hb : Readable F m.b) (ht : Readable F tag)
    (hn : 0 < t.N) (hr : 0 ≤ t.R) (he : t.R ≤ t.T)
    (hs : ∀ p, Solvent p m (π p) tag t F A)
    (v : FinPlace F) :
    ∃ C : ℝ, 0 < C ∧
    ∀ f, Clip f t.R t.η →
    ∀ r w, 0 < r → C * r ≤ w →
    ∀ (I : Type) [Fintype I] (s : Fold S I),
      s.Valid m F v.p → s.h ≤ C⁻¹ →
      Fare.Checkout ⟨m,s,v,π v.p,tag,r⟩ ⟨t.T,t.N,f⟩ w t.M := by
  obtain ⟨d,e,hd,he',price,ok⟩ := hs v.p
  let n : ℝ := count m F v.p
  obtain ⟨σ,hσ,ready⟩ := ok n
  obtain ⟨C,hC,hb',hc⟩ := thin F v.p hσ (n*A*(3*t.T))
  refine ⟨C,hC,?_⟩
  intro f hf r w hr' hw I _ s h hv
  obtain ⟨hshort,hg,hrat⟩ := hc h.pos hv
  let j : Fare F S I (Tag ι W) := ⟨m,s,v,π v.p,tag,r⟩
  let t' : Round := ⟨t.T,t.N,f⟩
  have hq : 0 ≤ t'.Q := mul_nonneg (by norm_num) (hr.trans he)
  have hj : j.Ready t' d e w := by
    refine ⟨⟨h,hr',hshort⟩,hu,t'.fit hn hf he,?_,hd,he'⟩
    have cap : 0 ≤ Leaf.capacity j.c t'.Q :=
      mul_nonneg (Finset.sum_nonneg (fun i _ => (mul_pos hr' (h.amp i)).le)) hq
    exact ((mul_le_of_le_one_left cap hg).trans (Fare.size (j:=j) h hm hr'.le ha hq)).trans_lt
      ((mul_lt_mul_of_pos_right hb' hr').trans_le hw)
  change j.Checkout t' w t.M
  refine ⟨d,e,⟨hj,?_⟩⟩
  intro v' α P hp
  have hv' : v' = bank F α := hp.toAt.visible
  subst v'
  have time : P.Timed α (j.rates t' d e) t (shore F v.p) d e σ :=
    ⟨hp.physical,hp.focused,hp.copies,(shore_eq F α).symm, by
      rw [shore_eq F α, basin.diff F α (v:=v) rfl];rfl,
      rfl,rfl,rfl,rfl,hf,hrat⟩
  intro x
  refine Port.Sail.fair (ready time j.l) (hj.safe hp)
    (Fare.light (j:=j) h hm hr'.le ha)
    (Fare.paint (j:=j) h hm hb ht) ?_
  exact fun i => ⟨_,(j.shows _).mpr rfl,price _⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
