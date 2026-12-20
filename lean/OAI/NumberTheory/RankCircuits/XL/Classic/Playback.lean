module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Microphone
public import OAI.NumberTheory.RankCircuits.XL.Classic.Purify
public import OAI.NumberTheory.RankCircuits.XL.Classic.Verse
public import OAI.NumberTheory.RankCircuits.XL.Classic.Voice

/-! Turning an approximate modular eigensystem into localized detecting tuples. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto

namespace Verse
open Music
variable {p : Primes} {N r : ℕ} {t : Primes → ℤ_[p]}
variable (s : Verse p N r t)

theorem cusp [NeZero N] (hd : Diagnostic p t) : ∃ f, s.plays f 1 ∧ Cusp f := by
  obtain ⟨f,hf⟩ := s.unit
  obtain ⟨q,⟨hq,hu⟩,he⟩ := ((hd N (NeZero.ne N)).and_eventually
    s.hecke).exists
  have hm := s.sub (he _ _ hf) (s.scale hf (q.val + 1))
  rw [map_add, map_natCast, map_one, mul_one, mul_one] at hm
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv'.mp hu
  have hn := s.scale hm b
  rw [hb] at hn
  exact ⟨_, hn, (wash_full (s.flag hf).sheet.full hq).smul _⟩

theorem cut : ∀ᶠ q in cofinite, ∀ f, s.plays f 1 → Cusp f → ∀ n : ℕ, 0 < n →
    ∃ g, s.plays g 1 ∧ Cusp g ∧ ∀ l : Ear p, echo l g = Purify.cut t q n (echo l f) := by
  filter_upwards [s.hecke] with q hq f hf hc n hn
  have aux (m : ℕ) : ∃ y a, s.plays y a ∧ (0 < m → a = 0) ∧ Cusp y ∧
      ∀ l : Ear p, echo l y = (deviation p t q ^ m) (echo l f) := by
    induction m with
    | zero => exact ⟨_,_,hf,by simp,hc,by simp⟩
    | succ m ih =>
      obtain ⟨y,a,hy,-,cy,ey⟩ := ih
      refine ⟨_,_,s.sub (hq _ _ hy) (s.scale hy (t q)), fun _ => sub_self _,
        (cy.hec q).sub (cy.smul _), fun l => ?_⟩
      rw [map_sub, cy.echo_hec, echo_tuning, ey, pow_succ', Module.End.mul_apply, deviation_apply]
  obtain ⟨y,a,hy,h0,cy,ey⟩ := aux n
  have hg := s.sub hf hy
  rw [h0 hn, sub_zero] at hg
  exact ⟨_,hg,hc.sub cy,fun l => by rw [map_sub, ey]; rfl⟩

include s in
theorem played [NeZero N] (hd : Diagnostic p t) (hs : Purify.Small p (Level.gamma0 N)) :
    Heard p N r t := by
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
  refine ⟨ι,fin,x, fun i => d i ∘ₗ SymH.val, fun i => ?_, ?_, ?_⟩
  · rw [← SymH.fixed_val, val]
    exact hc.echo_fixed _ (s.flag hf)
  · simp only [LinearMap.comp_apply, val, he f 1 hf hc, one_smul]
  · filter_upwards [s.hecke] with q hq
    simp only [LinearMap.comp_apply, SymH.val_Hec, val, ← hc.echo_hec,
      he _ _ (hq _ _ hf) (hc.hec q), mul_one]

end Verse

theorem Step.detect {p : Primes} {N r : ℕ} [NeZero N] {t : Primes → ℤ_[p]}
    (h : Step p N r t) (hd : Diagnostic p t) (hs : Purify.Small p (Level.gamma0 N)) :
    Heard p N r t :=
  h.verse.some.played hd hs

end OAI.NumberTheory.RankCircuits.XL.Classic
