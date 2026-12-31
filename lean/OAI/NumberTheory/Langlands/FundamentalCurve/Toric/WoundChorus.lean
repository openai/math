module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Wound
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ChoirChorus
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Throb
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Coil.DoubleThrob

/-!
# From coils to chorus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Compatible R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}
variable {s : Spin} {H : Axes R}

private lemma deepDial : 10^6 ≤ bigDial := by
  rw [bigDial]
  exact le_trans (by norm_num : (10:ℝ)^6 ≤ 2^20) (pow_le_pow_right₀ (by norm_num) (by decide))

namespace Coil.Wound
variable {u : Inlet H s.k} [Finite C] [Nonempty C] {c : Coil u C} {i : Ink T} [i.Good]
variable {m} {pz : Leaf T (Twin m) Z} {p : Leaf T A X}
variable {k : A → Fin s.d → ℤ}
variable {sh lg : Shoal} (h : c.Wound i pz p k sh lg)
include h

lemma step_up (n) (hm : m ≤ n) (hn : n < s.k) (z : Loop n) :
    c.throb i pz n (skewTo z) ≤
      c.throb i pz (n+1) (skewTo (Loop.up z)) + 4*(1/(n:ℝ)^2) := by
  obtain ⟨r,w,room,o⟩ := h.step n hm hn
  simpa [Function.comp_def,skewTo] using!
    c.doubleThrob i pz (skewTo z) hn room o

lemma last (hm : bigDial ≤ m) : ∃ z, 0.005 ≤ c.throb i pz s.k (skewTo z) := by
  have mp := deepDial.trans hm
  suffices ∀ n, m ≤ n → n ≤ s.k → ∃ z, 0.005 + 8/n ≤ c.throb i pz n (skewTo z) by
    obtain ⟨z,hz⟩ := this _ h.enough le_rfl
    exact ⟨z,(le_add_of_nonneg_right (by positivity)).trans hz⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base =>
    intro _
    obtain ⟨z,hz⟩ := h.first
    refine ⟨z, le_trans ?_ hz⟩
    have hp : 0 < (m:ℝ) := by linarith
    field_simp; linarith
  | succ n hn ih =>
    intro l
    obtain ⟨z,hz⟩ := ih (by omega)
    refine ⟨Loop.up z, ?_⟩
    have hp := mp.trans (Nat.cast_le.mpr hn)
    have np : 0 < (n:ℝ) := by linarith
    have e : 8/(↑(n+1):ℝ) + 4*(1/(n:ℝ)^2) ≤ 8/n := by
      push_cast
      field_simp
      linarith
    linarith [h.step_up n hn l z]

lemma chorus (hm : bigDial ≤ m) (su : 0 < s.u)
    {l} (tune : Tuning s l sh lg) (stop : Stopping i) :
    ∃ (U : Type) (W : Reg R) (d : Dial T (Grid s) U W) (F : BS W),
      d.Chorus F pz p k H i l := by
  obtain ⟨z,hz⟩ := h.last hm
  have sig j : (c.sound i s.k j).Signal := by
    refine ⟨i.clean_scan .., ?_⟩
    rw [← h.cap]
    exact i.capped_scan ..
  obtain ⟨B,Y,q,f,hf⟩ := stop (drumLoop T s.k) _
    (by norm_num : (0.0001:ℝ) < 0.0002) (by positivity : 0 < 1/s.u^10) sig h.raw
  refine ⟨_,_,(drumLoop T s.k).pad q,u.mixer.put f,?_⟩
  refine Dial.Choir.chorus tune ?_
  refine ⟨fun j => (hf j).1.signal,fun j => (hf j).2,⟨z,?_⟩,
    fun j => (h.halo j q (hf j).1).1, fun j => (h.halo j q (hf j).1).2⟩
  have e := u.valid.throb_kept (drumLoop T s.k) pz (skewTo z) q (fun j => (hf j).1)
  exact sub_le_iff_le_add.mpr (hz.trans e) |>.trans' (by norm_num)

end Coil.Wound

theorem Winds.sings (h : Winds H) (arc : ArcWalls H)
    (law : ∀ {a}, 0 < a → (H a).Law) (mix : HasMixer R)
    (stop : ∀ {T : Press R} (i : Ink T), [i.Good] → Stopping i) :
    Sings H := by
  intro m hm
  obtain ⟨l,S,hg,k⟩ := h m hm
  refine ⟨l,S,hg,?_⟩
  intro s hs hu T i _ hi A X Z pz p f hf
  obtain ⟨r,hr⟩ := arc s.k
  obtain ⟨M,hM⟩ := mix r.p r.pair r.sum
  obtain ⟨sh,lg,tune,C,hfC,hnC,c,w⟩ := k s hs hu ⟨r, law, hr, M, hM⟩ i hi pz p f hf
  exact w.chorus hm (by linarith [deepDial.trans hs.huge]) tune (stop i)
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
