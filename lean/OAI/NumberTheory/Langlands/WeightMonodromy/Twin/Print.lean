module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Seats
public import OAI.ArithmeticGeometry.Langlands.Codec.Carries
public import OAI.NumberTheory.Langlands.Tile.Patch
import OAI.SetTheory.Langlands.QuasiFew

/-! Twin tile and its gain estimate. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin

open ArithmeticGeometry.Langlands
open _root_.NumberField Module Real

structure Cut where
  pre : Bool
  post : Bool
  ne : pre ≠ post

def front (q : Bool) : Cut := ⟨q,!q,by cases q <;> decide⟩

def back (q : Bool) : Cut := ⟨!q,q,by cases q <;> decide⟩

lemma Cut.cases (s : Cut) (q : Bool) : q = s.pre ∨ q = s.post := by
  rcases s with ⟨_|_,_|_,h⟩ <;> cases q <;> first | exact (h rfl).elim | exact .inl rfl | exact .inr rfl

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
namespace Side
variable (s : Side F E)

def code : Codec E s.K := (Codec.exists_codec _ s.v.toPlace.denseRange).choose

lemma code_int : s.code.int = s.put := by
  change Codec.intHom s.code.emb = _
  rw [code, (Codec.exists_codec _ s.v.toPlace.denseRange).choose_spec]
  rfl

end Side

namespace ArrayPair
variable (A : ArrayPair F E)

lemma stamp_ok (q : Bool) (n : ℕ) (x : (A.s q).Tape n) :
    A.dip n ((A.s q).code.τ x) q = x := by
  change Word.mk _ ((A.s q).put _) = x
  rw [← (A.s q).code_int]
  exact (A.s q).code.red_τ _

def tile (o : Cut) (n : ℕ) : Tile (A.Γ n) ((A.s o.pre).Tape n) ((A.s o.post).Tape n) where
  top := Pi.evalRingHom _ o.pre
  tail := Pi.evalRingHom _ o.post
  sec x := A.dip n ((A.s o.pre).code.τ x)
  top_sec := A.stamp_ok o.pre n
  sec_zero := by rw [Codec.τ_zero, map_zero]
  inj := AddMonoidHom.single (fun q => (A.s q).Tape n) o.post
  injective := by
    intro x y h
    simpa using congrFun h o.post
  top_eq_zero_iff x := by
    change x o.pre = 0 ↔ ∃ y, Pi.single o.post y = x
    constructor
    · intro e
      refine ⟨x o.post, ?_⟩
      funext q
      rcases o.cases q with rfl|rfl <;> simp [o.ne, e]
    · rintro ⟨_,rfl⟩; simp [o.ne]
  inj_tail_mul x y := by
    change Pi.single o.post (x o.post * y) = x * Pi.single o.post y
    funext q
    rcases o.cases q with rfl|rfl <;> simp [o.ne]

lemma loss (o : Cut) (n : ℕ) : (A.tile o n).loss ≤ log (A.s o.pre).code.carry :=
  (((A.s o.pre).code.fewAdd_τ _).postcomp (A.dip n)).quasiLoss_le

end ArrayPair

private abbrev d (E : Type) [Field E] [NumberField E] : ℝ := (finrank ℚ E : ℝ)

private lemma dp (E : Type) [Field E] [NumberField E] : 0 < d E := by
  exact_mod_cast Module.finrank_pos (R := ℚ) (M := E)

private def span (E : Type) [Field E] [NumberField E] (n : ℕ) : ℝ :=
  exp (log 2 * n / d E)

private lemma span_one (E : Type) [Field E] [NumberField E] (n : ℕ) : 1 ≤ span E n :=
  one_le_exp (div_nonneg (mul_nonneg log2_pos.le (by positivity)) (dp E).le)

private lemma size (s : Side F E) (n : ℕ) : s.code.base ^ s.prec n ≤ span E n := by
  rw [span, ← Real.log_le_iff_le_exp (by have := s.code.base_pos; positivity),
    le_div_iff₀ (dp E), mul_comm, ← Real.log_pow, ← s.code.card, s.log_card]
  exact s.size_upper n

namespace ArrayPair

open Combinatorics.Langlands

variable (A : ArrayPair F E)

private lemma patch (o : Cut) (n : ℕ) (x : A.Γ n) (hx : x ∈ (A.tile o n).patch) :
    ∃ z : 𝓞 E, A.dip n z = x ∧ house (z : E) ≤ 2 * (A.s o.pre).code.C * span E n := by
  let s := A.s o.pre
  obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩ := hx
  refine ⟨s.code.τ a - s.code.τ b, map_sub _ _ _, ?_⟩
  rw [mul_assoc, two_mul]
  have h (u : s.Tape n) := (s.code.house_τ u).trans
    (mul_le_mul_of_nonneg_left (size s n) s.code.C_pos.le)
  exact (House.house_sub_le _ _).trans (add_le_add (h a) (h b))

private lemma stamp_count (n : ℕ) (X : Set (A.Γ n)) (T : ℝ) (hT : 0 ≤ T) (f : 𝓞 E → A.Γ n)
    (h : ∀ x ∈ X, ∃ z : 𝓞 E, f z = x ∧ house (z : E) ≤ T) :
    logSize X ≤ d E * log (2*T+1) := by
  let S := {z : 𝓞 E | house (z : E) ≤ T}
  have hc := (A.s true).code.card 0
  rw [pow_zero, one_pow] at hc
  have : Subsingleton (Word (A.s true).K 0) :=
    (Nat.card_eq_one_iff_unique.mp (by exact_mod_cast hc)).1
  obtain ⟨hf,hc⟩ := (A.s true).code.packing (n := 0) hT 0 (S := S)
    (fun z hz => ⟨Subsingleton.elim .., by rw [pow_zero, mul_one]; exact hz⟩)
  have hs : X ⊆ f '' S := by
    intro x hx
    obtain ⟨z,hz,hz'⟩ := h x hx
    exact ⟨_,hz',hz⟩
  refine (logSize_mono hs).trans ((logSize_image_le _ _ hf).trans ?_)
  rw [← log_pow]
  have hne : S.Nonempty := ⟨0,(House.house_zero.trans_le hT)⟩
  exact log_le_log (by exact_mod_cast Set.ncard_pos hf |>.mpr hne) hc

private lemma wet_mul_add {z} (hz : A.Mild z) (u v : 𝓞 E) (n) :
    A.wet n (z * u + v) = A.wet n z * A.dip n u + A.dip n v := by
  funext q
  let s := A.s q
  change Word.red _ (algebraMap E s.K (z * u + v)) =
    Word.red _ _ * Word.mk _ (s.put u) + Word.mk _ (s.put v)
  rw [map_add, map_mul, ← Word.red_val, ← Word.red_val]
  have h (w : 𝓞 E) : ‖algebraMap E s.K (w:E)‖ ≤ 1 := (s.put w).property
  rw [Word.red_add (by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hz q)).trans (h u)) (h v),
    Word.red_mul (hz q) (h u)]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Sending a low tile difference through a small-height scalar costs at
most a height term and the slack of the high tile. -/
lemma gain (o p : Cut) (H : ℝ) (hH : 0 < H) (w : 𝓞 E) :
    ∃ D : ℝ, ∀ (n : ℕ) (y : ℝ), 0 ≤ y → ∀ z, A.Mild z → Clears z (H * exp y) →
      (A.tile o n).gain (A.tile p n) (A.dip n w * A.wet n z) ≤
        log 2 * n + finrank ℚ E * y + D - log (Nat.card ((A.s p.pre).Tape n)) := by
  let a := 2 * (A.s o.pre).code.C
  let b := 2 * (A.s p.pre).code.C
  let c := H * (house (w:E) * a + b)
  have hw0 := house_nonneg (w:E)
  have ha : 0 < a := mul_pos (by norm_num) (A.s o.pre).code.C_pos
  have hb : 0 < b := mul_pos (by norm_num) (A.s p.pre).code.C_pos
  have hc : 0 < c := by unfold c; positivity
  refine ⟨d E * log (2*c + 1), fun n y hy z hz hc' => ?_⟩
  obtain ⟨m,hm,hb',hi,hn⟩ := hc'
  rw [Tile.gain_eq]
  apply sub_le_sub _ (A.tile p n).le_patch_vol
  have hw := span_one E n
  have hwn : 0 < span E n := zero_lt_one.trans_le hw
  refine (A.stamp_count n _ (c * exp y * span E n) (by positivity) (fun t => A.wet n ((t:E)/m)) ?_).trans ?_
  · rintro _ ⟨_,⟨x,hx,rfl⟩,x',hx',rfl⟩
    obtain ⟨u,rfl,hu⟩ := A.patch o n _ hx
    obtain ⟨v,rfl,hv⟩ := A.patch p n _ hx'
    let l : 𝓞 E := ⟨m*z,hi⟩
    refine ⟨l * (w*u) + m*v, ?_, ?_⟩
    · have hm' : (m : E) ≠ 0 := by exact_mod_cast hm.ne'
      rw [show ((l * (w*u) + m*v : 𝓞 E) : E) / m = z * ↑(w*u) + v by
        rw [div_eq_iff hm']
        simp [l]; ring]
      rw [A.wet_mul_add hz, map_mul]
      ring
    · push_cast
      have hl : house (l : E) ≤ H * exp y :=
        (pi_norm_le_iff_of_nonneg hn.nonneg).mpr (fun u => (hn.map u).norm_le)
      have hm' : house (m:E) ≤ H * exp y := by
        apply (pi_norm_le_iff_of_nonneg hn.nonneg).mpr
        simpa using hb'
      refine (house_add_le ..).trans ((add_le_add (house_mul_le ..)
        (house_mul_le ..)).trans ?_)
      have e : house ((w:E)*u) ≤ house (w:E) * (a * span E n) :=
        (house_mul_le ..).trans (mul_le_mul_of_nonneg_left hu hw0)
      refine (add_le_add (mul_le_mul hl e (house_nonneg _) hn.nonneg)
        (mul_le_mul hm' (show _ ≤ b * _ from hv) (house_nonneg _) hn.nonneg)).trans ?_
      unfold c
      exact le_of_eq (by ring)
  · have ht : 2 * (c * exp y * span E n) + 1 ≤ (2*c + 1) * exp y * span E n := by
      nlinarith [one_le_mul_of_one_le_of_one_le (one_le_exp hy) hw]
    have ht' := log_le_log (by positivity) ht
    rw [log_mul (by positivity) hwn.ne', log_mul (by positivity) (by positivity),
      log_exp, span, log_exp] at ht'
    refine (mul_le_mul_of_nonneg_left ht' (dp E).le).trans ?_
    rw [mul_add, mul_div_cancel₀ _ (dp E).ne']
    unfold d
    linarith

end ArrayPair
end OAI.NumberTheory.Langlands.WeightMonodromy.Twin
