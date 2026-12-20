/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Table

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo

open Square ScaleSeq Igneous HX
set_option synthInstance.maxSize 4096

variable {ξ ε : ℝˢ} {s t : Slot}

lemma Sector.live (h : Sector ξ ε s) (e : ε ≼ 1) (z : Station) :
    z.Live s := by trop

lemma Sector.good (h : Sector ξ ε s) (e : ε ≼ 1) {g : Scale}
    (he : g.Mod ε⁻¹) (hx : g.Mod ξ⁻¹) : s.Good g := by trop

namespace Grove

/-- Frequency arc in a positive compactum (not necessarily narrow). -/
@[trop_unfold] def Zone (r : Grove) : Prop :=
  Size r.a 1 ∧ r.a < r.b ∧ r.b ≤ 2*r.a

lemma num_eq (r : Grove) : r.p.num = std (r.prime.val : ℝ) := by
  unfold p
  standardize; rfl

lemma log_eq (r : Grove) : r.p.log = std (Real.log r.prime.val) := by
  unfold p
  standardize; rfl


lemma num (r : Grove) : Size r.p.num 1 := by trop [r.num_eq]
lemma log (r : Grove) : Size r.p.log 1 := by trop [r.log_eq]
lemma power (r : Grove) (n : ℤ) : Size (r.p.num^n) 1 := by
  have e : r.p.num^n = std ((r.prime.val : ℝ)^n) := by
    rw [r.num_eq]; standardize; rfl
  have p : 0 < r.p.num := by trop
  trop [zpow_pos p n]

lemma has (r : Grove) (z : Archive) : z.main.Has r.p :=
  (z.main_primes _).mpr (by trop [r.num])

variable {r : Grove}

lemma Well.zone (h : r.Well ξ) (x : ξ ≺ 1) : r.Zone := by
  refine ⟨h.1,h.2.1,?_⟩
  have l : r.ell ≤ std (Real.log 2) := by
    have l0 : 0 < std (Real.log 2) := by standardize; positivity
    trop
  unfold ell at l
  have p := h.1.1
  have q := p.trans h.2.1
  generalize r.a = a, r.b = b at *
  standardize with p q l
  apply (div_le_iff₀ p).mp
  exact (Real.log_le_log_iff (by positivity) (by norm_num)).mp l


lemma Zone.ok (hz : r.Zone) {w h} (W : Size w ε) (H : Size h ε)
    (e : ε ≼ 1) (z : Archive) : (r.pane w h).OK z.main := by
  unfold Aperture.OK pane
  dsimp only
  refine ⟨r.has _,hz.1.1,hz.2.1.le,hz.2.2.trans ?_,?_⟩
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by trop) hz.1.1.le
  · trop

variable {i j : ℤ}

lemma Tag.same (hs : r.Tag ε i s) (ht : r.Tag ε i t) : s.I = t.I :=
  HB.ext (hs.1.trans ht.1.symm) (hs.2.1.trans ht.2.1.symm)

lemma Tag.aligned (hs : r.Tag ε i s) (w h) : (r.pane w h).Aligned s := by
  have e : r.p.num^(std i) = r.p.num^i := by standardize; rfl
  exact ⟨std i,e.symm ▸ hs.1,e.symm ▸ hs.2.1⟩

lemma Tag.ell (hs : r.Tag ε i s) : s.ell = r.ell := by
  have : s.ell = hlog (s.b/s.a) := by standardize; rfl
  rw [this,← (hs.aligned 0 0).ratio]
  rfl

lemma Tag.sector (hs : r.Tag ε i s) (hz : r.Well ξ) :
    Sector ξ ε s := by trop [r.power i,hs.ell]

lemma Tag.live (hs : r.Tag ε i s) (hz : r.Zone) (e : ε ≼ 1) (z : Station) :
    z.Live s := by trop [r.power i]

lemma Tag.pairing (hs : r.Tag ε i s) (ht : r.Tag ε j t) (ij : i < j)
    (hz : r.Zone) (e : ε ≼ 1) (z : Archive) :
    z.main.Pairing s t r.p (std (j-i).toNat) := by
  have k : ∀ u, u * r.p.num^j = r.p.num^(std (j-i).toNat) * (u * r.p.num^i) := by
    have q : 0 < r.p.num := (r.num).1
    intro u
    rw [mul_left_comm _ u]
    congr 1
    have l : r.p.num^(std (j-i).toNat) = r.p.num^(j-i) := by
      standardize; rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    rw [l, ← zpow_add₀ q.ne', sub_add_cancel]
  exact ⟨hs.live hz e _,ht.live hz e _,r.has _, by standardize; omega,
    by rw [hs.1,ht.1,← k], by rw [hs.2.1,ht.2.1,← k]⟩

lemma Zone.slot (hz : r.Zone) (i : ℤ) {b} (B : Size b ε) :
    ∃ s, r.Tag ε i s ∧ s.t = b := by
  have p := (r.power i).1
  have f := mul_pos hz.1.1 p
  have l := mul_lt_mul_of_pos_right hz.2.1 p
  have u := mul_le_mul_of_nonneg_right hz.2.2 p.le
  rw [mul_assoc] at u
  let v := HB.mk _ _ f l
  have k : v.b ≤ 2*v.a := by simpa [v] using u
  refine ⟨Slot.mk v b B.1 k,?_⟩
  simpa [Tag,Slot.a,Slot.b,v] using B

lemma Tag.lens_depth (hs : r.Tag ε i s) (ht : r.Tag ε j t) (hz : r.Zone) :
    Size ((t.t + s.t)*r.p.log/t.a) ε := by trop [r.power j,r.log]

end Grove

lemma hi_kill {z : Station} {p k}
    (h : z.Pairing s t p k) :
    (z.Y t p .canon).rollIm (z.G.res ((t.t + s.t)*p.log/t.a)) ≤ (z.hi s t p).ker := by
  have l := z.le_lo_ker h
  rw [← Hom.preimage_bot,← Hom.image_le,Hom.image_rollIm,(z.lo_surj h).range] at l
  rw [← Hom.preimage_bot,← Hom.image_le,Hom.image_rollIm,(z.hi_surj h).range]
  exact l
