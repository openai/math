module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Path
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Bundle

/-!
# Activation along a chain

A `Ladder` of bands for the prefixes specifies the guard intervals
and short/clean hypotheses. Drive is read at order d, chain length m,
output order k. We also use a scalar reading on the anchor: it is
unneeded when k ≤ md. The formula interpolating order targets uses
a total of max(k,md) units; after j steps we still withhold (m-j)d
of them.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open Chain Template MT NumberField Slots

/-- Anchor scalar temperature. -/
def anchorHeat (X : ℝ) (m k d : ℕ) (H : ℝ) :=
  boost X m (slope k H (m*d)) / ratio X

lemma anchor_cold (X : ℝ) {m k d : ℕ} (H) (hk : k ≤ m*d) :
    anchorHeat X m k d H = 0 := by
  simp [anchorHeat,boost,slope,Nat.sub_eq_zero_of_le hk]

variable {m k d i j l r : ℕ} {X H : ℝ}

lemma feed_nonneg (hX : Large X) (hH : 0 ≤ H) (m) : 0 ≤ feed X m H :=
  div_nonneg (boost_nonneg hX hH _) (Nat.cast_nonneg _)

lemma feed_le (hX : Large X) (hH : 0 ≤ H) (hm : 1 ≤ m) :
    feed X m H ≤ boost X m H :=
  div_le_self (boost_nonneg hX hH _) (by exact_mod_cast hm)

namespace Activate

def fuel (X : ℝ) (m k d : ℕ) (H : ℝ) (j i : ℕ) :=
  slope (max k (m*d)) (boost X m H) ((m-j)*d+i)

def heat (X : ℝ) (m k d : ℕ) (H : ℝ) (j i : ℕ) :=
  trail X (fuel X m k d H j i) j

lemma scale (X : ℝ) (m n : ℕ) (H : ℝ) (i) :
    slope n (boost X m H) i = boost X m (slope n H i) := by
  unfold boost slope; ring

lemma first : heat X m k d H 0 0 = anchorHeat X m k d H := by
  rw [heat,fuel,trail.zero,Nat.sub_zero,Nat.add_zero,scale,anchorHeat]
  rcases le_total k (m*d) with h|h
  · simp [max_eq_right h,slope,Nat.sub_eq_zero_of_le h]
  rw [max_eq_left h]

lemma slope_mono (hH : 0 ≤ H) (hm : k ≤ m) :
    slope k H i ≤ slope m H i := by
  rcases le_or_gt k i with h|h
  · simpa [slope,Nat.sub_eq_zero_of_le h] using slope_nonneg m hH i
  have hk : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have le : (k:ℝ) ≤ m := Nat.cast_le.mpr hm
  rw [slope,slope,Nat.cast_sub h.le,Nat.cast_sub (h.le.trans hm)]
  apply mul_le_mul_of_nonneg_left _ hH
  rw [div_le_div_iff₀ hk (hk.trans_le le)]
  linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) i)]


lemma trail_mono (hX : Large X) {u v : ℝ} (he : u ≤ v) (j) :
    trail X u j ≤ trail X v j :=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he (hX.weight_pos _).le)
    (Real.exp_pos _).le

variable (hX : Large X) (hH : 0 ≤ H)
include hX hH

lemma last : slope k H i ≤ heat X m k d H m i := by
  rw [heat,fuel,scale,trail_boost hX,tsub_self,zero_mul,zero_add]
  exact slope_mono hH (le_max_left ..)

lemma fuel_nonneg : 0 ≤ fuel X m k d H j i :=
  slope_nonneg _ (boost_nonneg hX hH _) _

lemma nonneg : 0 ≤ heat X m k d H j i :=
  trail.nonneg hX (fuel_nonneg hX hH) _

lemma anti : Antitone (heat X m k d H j) :=
  fun _ _ h => trail_mono hX
    (slope_anti _ (boost_nonneg hX hH _) (Nat.add_le_add_left h _)) _

lemma cap (hj : 1 ≤ j) : heat X m k d H j i ≤ boost X m H :=
  (trail.le hX (fuel_nonneg hX hH) hj).trans (slope_le _ (boost_nonneg hX hH _) _)

lemma fuel_step (hd : 1 ≤ d) (hj : j < m) (hi : l+r ≤ i) :
    fuel X m k d H (j+1) i ≤ fuel X m k d H j l + slope d (feed X m H) r := by
  let n := max k (m*d)
  have h : n - ((m-(j+1))*d + i) ≤ n - ((m-j)*d + l) + (d-r) := by
    rw [show m-j = m-(j+1)+1 by omega,Nat.add_mul,Nat.one_mul]
    omega
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hn : (m:ℝ)*d ≤ n := by exact_mod_cast le_max_right k (m*d)
  have e := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg (α:=ℝ) n))
    (boost_nonneg hX hH m)
  rw [Nat.cast_add,add_div,mul_add] at e
  refine e.trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hm hd') hn)
    (boost_nonneg hX hH m)).trans_eq ?_
  rw [slope,feed]
  field_simp

omit hX in
lemma step {t : Template X} (ht : t.Good) (hd : 1 ≤ d) (hm : (m:ℝ) ≤ X) (hj : j < m)
    {a b c} (ha : a ∈ t.strip m j) (hb : b ∈ t.drive) (hc : c ∈ t.strip m (j+1))
    {u v} (hs : u + v = 1) (he : u*a.2 + v*b.2 = c.2) (hi : l+r ≤ i) :
    heat X m k d H (j+1) i ≤ u * heat X m k d H j l + v * slope d (feed X m H) r := by
  rw [heat]
  refine (trail_mono ht.big (fuel_step ht.big hH hd hj hi) _).trans ?_
  rw [trail,add_div,add_mul]
  exact add_le_add
    (trail.step ht hm (fuel_nonneg ht.big hH) hj ha hb hc hs he).1
    (trail.step ht hm (slope_nonneg _ (feed_nonneg ht.big hH _) _) hj ha hb hc hs he).2

end Activate

variable {K : GField} {p : ℕ} [Fact p.Prime]

variable {B : Bank} [Fine B] {S : Slots B.geo K} {σ : K →+* Cp p}
  {J I : Band K.G} {M : Model B}
  {t : Template X} {x : ℕ → Ω → 𝓞 K} {b : Ω → 𝓞 K}

omit [Fine B] in
private lemma rampPad (g : Geometry S σ) {s} :
    S.step I s k (slope d H) ≤ S.ramp I s d H := by
  apply step_le_iff.mpr
  intro i h
  rcases lt_or_ge i d with hi|hi
  · exact le_step hi
  rw [g.box_cold _ _ _ (by simp [slope,Nat.sub_eq_zero_of_le hi])]
  exact bot_le

open Activate Filter

lemma Path.activate (g : Active B S σ)
    (ht : t.Good) (hm : (m:ℝ) ≤ X) (hd : 1 ≤ d) (hH : 0 ≤ H)
    (bands : Ladder X m σ J I)
    (hx : Path M t m (boost X m H) b x)
    (ha : Warm M (anchorHeat X m k d H) (x 0))
    (hb : M.Ear (S.ramp I Set.univ d (feed X m H)) b) :
    M.Ear (S.ramp J Set.univ k H) (x m) := by
  obtain ⟨V,hV,ladder⟩ := bands.bands
  have hd' := feed_nonneg ht.big hH m
  have hread j (hj : j ≤ m) :
      M.Ear (S.step (V j) (t.strip m j) k (heat X m k d H j)) (x j) := by
    induction j with
    | zero =>
      rw [← first] at ha
      exact ha.ear (g.step_bound _ _ (nonneg ht.big hH) (fun i _ => anti ht.big hH (Nat.zero_le i)))
    | succ j ih =>
      have hl : j < m := hj
      obtain ⟨short,clean,pull⟩ := ladder j hl
      have pay : Charge (V j) I (V (j+1)) (t.strip m j) t.drive (t.strip m (j+1))
          k (heat X m k d H j) (slope d (feed X m H)) (heat X m k d H (j+1)) := by
        intro a ha b hb c hc u v _ _ hs he
        obtain ⟨e,f,he',hf,rfl,rfl⟩ := ht.shares hm hl ha hb hc hs (by rwa [one_mul])
        refine ⟨?_,?_,?_,fun _ _ _ hi _ => Activate.step hH ht hd hm hl ha hb hc hs he hi⟩
        · exact div_pos (mul_pos (by positivity) (ht.big.weight_pos _)) (ht.big.weight_pos _)
        · exact div_pos (by positivity) (ht.big.weight_pos _)
        · simp only [one_mul]
          exact fun r i hi => ⟨(pull r i hi e he').1,(pull r i hi f hf).2⟩
      have hb' : M.Ear (S.step I t.drive k (slope d (feed X m H))) b :=
        hb.mono ((g.step_mono le_rfl (Eventually.of_forall fun _ _ => trivial) le_rfl
          (fun _ _ => le_rfl)).trans (rampPad g.toGeometry))
      have he : M.Ear _ (x j*b) :=
        g.binary (ht.sector_strip hm hl.le) ht.sector_drive (ht.sector_strip hm hj)
          short clean (anti ht.big hH |>.antitoneOn _) (slope_anti _ hd' |>.antitoneOn _)
          pay (hx.strip hl.le) hx.drive (ih hl.le) hb'
      have hz := (hx.err hl).ear (g.lit_step (V (j+1)) (t.measurable_strip ..)
        (boost_nonneg ht.big hH m) (fun i (_ : i < k) => cap ht.big hH (k:=k) (i:=i) (d:=d) (Nat.succ_pos j)))
      simpa only [sub_sub_cancel] using ear_sub he hz
  exact (g.full_step (t.measurable_strip ..) (hx.strip le_rfl) (hread m le_rfl)).mono
    (g.step_mono hV EventuallyLE.rfl le_rfl (fun _ _ => last ht.big hH))

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
