module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SpotlightDefs
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print.Bright
import OAI.ArithmeticGeometry.Langlands.Marker.Thermostat
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print.Sound.Tokens

/-!
# Paid beams provide bright scripts
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S} {D : Hub}
    {X : Print K d D} {P : d.I ⊕ d.J → Param (galMask K S)} {w : d.Wire D.K}
    {m : Modulation S}

open BlochKato Cal LinearAlgebra.Langlands.MatrixTape EN

private noncomputable abbrev beam (w : d.Wire D.K) (m : Modulation S) : Glimmer D where
  J := S
  m := m
  ℓ := ℓ
  I := d.I ⊕ d.J
  d := d.size
  mark := w.marker m
  k := d.k
  sharp := d.sharp

namespace Sound

open ArithmeticGeometry.Langlands

variable (h : X.Sound P w m) {k : ℕ}
include h

private lemma descends :
    (beam w m).Descends X.C.mask (X.C.F k) k where
  mask := h.mask
  index := h.index
  amp hg := (h.desc (h.proj_zero hg)).2.2
  tag hg := congrArg Marker.toTag (h.sig_desc hg)

variable {R : Roll K}

private lemma rel_on
    {s : Script (X.C.surface R k).D (Strip (D.W k) (Shape d.size))}
    (hs : (beam w m).Shines s)
    (y) (hy : X.C.paint (X.C.blur k y).2 = 1)
    {g : S} (hg : (X.C.F k).proj g = X.C.record k y) :
    s.rel y = ((w.marker m g).tag k).tone (X.temperature m (X.C.blur k y)) := by
  obtain ⟨g',hg',hc⟩ := h.record_color y hy
  rw [temperature, ← (h.desc ((h.proj_zero (hg.trans hg'.symm)).trans hc)).2.2]
  exact hs.on hg.symm

private lemma bright
    (hd : d.Basic) (hm : m.Basic) (hw : ∀ g, (w.marker m g).Valid)
    {E : Engine (X.C.surface R k)}
    (hr : E.X.rate (Lab.ofFinite (D.W k)) = 1)
    {s : Script (X.C.surface R k).D (Strip (D.W k) (Shape d.size))}
    (hs : (beam w m).Shines s) :
    X.Bright w m E s where
  valid := hs.valid
  only := hs.only
  dark y hz := by
    by_cases hy : X.C.paint (X.C.blur k y).2 = 1
    · obtain ⟨g,hg,_⟩ := h.record_color y hy
      have hn := h.lit_norm hd hm hy
      rw [hz, norm_zero] at hn
      have ht := (mul_eq_zero.mp hn.symm).resolve_right (by positivity)
      rw [h.rel_on hs y hy hg, ht, Marker.Tag.tone_zero]
    · exact hs.off (mt (X.C.dye_record_eq_one k y).mp hy)
  trans y hz g hg u hu := by
    have hy : X.C.paint (X.C.blur k y).2 = 1 := by
      by_contra hn
      exact hz (h.lit_off hn)
    rw [h.rel_on hs y hy hg]
    have ht := norm_pos_iff.mpr hz
    rw [h.lit_norm hd hm hy] at ht
    let : Unique (Sq 1) := ⟨inferInstance, fun _ => Subsingleton.elim _ _⟩
    exact (hw g).tone_pair _ hu (pos_of_mul_pos_left ht (Real.sqrt_nonneg _)) hr

theorem fuse [Annuli.Pricer]
    (hd : d.Basic) (hm : m.Good ℓ)
    (hw : Marking.Valid (w.marker m) m ℓ d.k d.sharp)
    {T : Theater X.C R} (ht : T.Good D 1)
    (hp : ∀ k, Paid D (T k)) (k) (hk : 0 < k) :
    ∃ s, X.Bright w m (T k) s ∧ -m.budget d.k d.sharp ≤ (T k).pay ⟨s, 0⟩ := by
  obtain ⟨s,hs,pay⟩ := hp k hk (beam w m) ⟨hm,hw⟩ h.descends
  exact ⟨s, h.bright hd hm.basic hw.valid (ht.rate hk) hs, pay⟩

end Sound
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print
