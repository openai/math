module

public import OAI.NumberTheory.RankCircuits.XL.Classic.Playback
public import OAI.NumberTheory.RankCircuits.XL.Auto.WidthAPI

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Classic Auto Filter

def Stereo (p : Primes) (t : Primes → ℤ_[p]) (r : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → SymH p t)
      (d : ι → SymH p t →ₗ[ℤ_[p]] Divs p),
    ∀ᶠ q in cofinite,
      (∑ i, d i (Hec q (x i))) = t q • Divs.coin p r ∧
      ∀ᶠ l in cofinite,
        (∑ i, d i (Hec l (Hec q (x i)))) = (t l * t q) • Divs.coin p r

open Music

variable {p : Primes} {t : Primes → ℤ_[p]} {N r : ℕ}

lemma stereo_verse [NeZero N] [Width] (s : Verse p N r t)
    (hd : Diagnostic p t) : Stereo p t r := by
  have hs : Purify.Small p (Level.gamma0 N) :=
    ⟨fun _ _ => Width.torsion_symbol _ _, Width.finite_symbol _ (Level.good_gamma0 _)⟩
  obtain ⟨ι,fin,ls,d,h⟩ := microphone N s.l
  have he (f a) (hf : s.plays f a) (hc : Cusp f) :
      ∑ i, d i (echo (ls i) f) = a • Divs.coin p r :=
    (h _ (s.flag hf).sheet hc).trans (s.value hf)
  let good := fun x => ∃ f, s.plays f 1 ∧ Cusp f ∧ x = fun i => echo (ls i) f
  have hg : ∃ x, good x := by
    obtain ⟨f,hf,hc⟩ := s.cusp hd
    exact ⟨_, f,hf,hc,rfl⟩
  have hl : ∀ x, good x → ∀ i, Fixed (Level.gamma0 N) (x i) := by
    rintro _ ⟨f,hf,hc,rfl⟩ i
    exact hc.echo_fixed _ (s.flag hf)
  have el : ∃ x, good x ∧ ∀ i, Localized p t (x i) := by
    refine Purify.localize t hs _ hg hl ?_
    filter_upwards [s.cut] with q hq
    rintro _ ⟨f,hf,hc,rfl⟩ n hn
    obtain ⟨g,hg,cg,eg⟩ := hq f hf hc n hn
    exact ⟨g,hg,cg,funext fun i => (eg _).symm⟩
  obtain ⟨_,⟨f,hf,hc,rfl⟩,hlocal⟩ := el
  let x (i) : SymH p t :=
    SymH.of _ (hc.echo_center _ (Flagged.center (s.flag hf))) (hlocal i)
  have val (i) : SymH.val (x i) = echo (ls i) f := SymH.val_of ..
  refine ⟨ι,fin,x, fun i => d i ∘ₗ SymH.val, ?_⟩
  filter_upwards [s.hecke] with q hq
  constructor
  · simp only [LinearMap.comp_apply, SymH.val_Hec, val, ← hc.echo_hec,
      he _ _ (hq _ _ hf) (hc.hec q), mul_one]
  filter_upwards [s.hecke] with l hl
  simp only [LinearMap.comp_apply, SymH.val_Hec, val, ← hc.echo_hec,
    ← (hc.hec q).echo_hec, he _ _ (hl _ _ (hq _ _ hf)) ((hc.hec q).hec l), mul_one]

lemma stereo_bud [NeZero N] [Width] (h : Bud p N t)
    (hd : Diagnostic p t) (r : ℕ) : Stereo p t r :=
  let ⟨_,step⟩ := h r
  stereo_verse step.verse.some hd

end OAI.NumberTheory.RankCircuits.LT.Outer
