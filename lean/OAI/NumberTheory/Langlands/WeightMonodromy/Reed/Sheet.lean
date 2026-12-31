module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Brake
import OAI.NumberTheory.Langlands.WeightMonodromy.Turns
import OAI.NumberTheory.Langlands.WeightMonodromy.Digits
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Basics of local masters

One finite layer (sheet), digit and amplitude shifts. On static bands they are
slots. With only digit coordinate they are literal finite digit taps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open EN _root_.NumberField Mesh Thick MT

namespace Reed

open ArithmeticGeometry.Langlands ArithmeticIntersections

open Jets Analysis.Langlands.Square Vox
open scoped Echo.Console

variable {q : Nat.Primes} [Fact q.val.Prime] {K : GField} {B : Bank} {O : Optic B q .base}
    (R : Reed O) [Echo.Console B]

lemma note_coprime {n : ℕ} (h : Nat.Coprime q n)
    {x : AinfOrder q K} (hx : Playable x) {f} (hf : Strip q f) :
    (n : AinfOrder q K) • R.slot K f x = R.slot K f x := by
  obtain ⟨d,m⟩ := R.wet hf hx
  change R.slot K f x ≤ R.sea K d f at m
  rw [← R.slot_p K hf] at m
  have hz := mem_ann.mp (ann_anti m (R.slot_kill hf ((Playable.nat_p q K).pow d)))
  have hs := R.slot_stable hf hx
  refine le_antisymm (hs _) ?_
  have hc : IsCoprime ((q.val : AinfOrder q K)^d) (n : AinfOrder q K) :=
    h.cast.pow_left
  nth_rw 1 [← one_smul (AinfOrder q K) (R.slot K f x)]
  exact hs.span (by simp [hz]) (mem_boxPair.mpr hc)

variable [BoxBranchAPI] (w : Site K q) (j : ℕ)

lemma mosaic_shift (v) (d) (δ : Digits) (t) :
    (R.mosaic w.emb v (tileDepth q (δ q) j + d) Set.univ t (shell q)).pull
        (.mulLeft (δ.factor j : 𝓞 K)) =
      R.mosaic w.emb v d Set.univ t (shell q) := by
  have f := fun n => R.fabric w.emb v n .univ t
  refine divide v (all q) ?_ ?_ ?_
  · rw [(f _).empty,(f _).empty,Echo.pull_bot]
  · intro I i _ a ha l
    obtain ⟨n,hc,e⟩ := δ.factor_split q j
    change δ.factor j = q.val^tileDepth q (δ q) j * n at e
    have hf := i.strip .univ t
    have hx := play_word w.emb (v a) d
    have mul (k) : word w.emb (v a) (k+d) = q.val^k * word w.emb (v a) d := by
      rw [word,word,pow_add]; ring
    rw [R.mosaic_flat _ _ _ ha l,R.mosaic_flat _ _ _ ha l,noteAt,R.listen_pull,
      show mic q K (δ.factor j) = n * q.val^tileDepth q (δ q) j by
        change algebraMap (𝓞 K) _ (δ.factor j) = _
        rw [map_natCast,e,Nat.cast_mul,Nat.cast_pow,mul_comm],
      mul_smul,mul, R.slot_mul hf ((Playable.nat_p q K).pow _) hx,R.note_coprime hc hx hf]
    rfl
  · intro _ _ i j _ a b
    rw [(f _).union i j,Echo.pull_sup,(f _).union i j,a,b]


lemma sheet_mono {x y : StepProfile K.G} {d e t u : ℝ} (h : x ≤ y) (le : d ≤ e)
    (ht : t ≤ max u 0) : R.sheet w j x d t ≤ R.sheet w j y e u :=
  R.mosaic_mono _ _ _ (all q) .univ .univ (fun _ => sketch_mono h le_rfl (N_pos j).le)
    (steps_mono (div_le_div_of_nonneg_right le (pos_log_prime q).le) j) .rfl (by
      simpa only [max_mul_of_nonneg _ _ (N_pos j).le, zero_mul] using
        mul_le_mul_of_nonneg_right ht (N_pos j).le)

lemma sheet_bound (x d t) : (R.sheet w j x d t).Bound (max t 0 * N j) := by
  rw [max_mul_of_nonneg _ _ (N_pos j).le, zero_mul]
  exact (R.mosaic_lit _ _ _ .univ _ (all q)).facts.bound

lemma sheet_drop (x d t) {u} (hu : 0 ≤ u) :
    (R.sheet w j x d t).drop (u * N j) = R.sheet w j x d (t-u) := by
  unfold sheet
  rw [R.mosaic_drop _ _ _ (all q) .univ _ (mul_nonneg hu (N_pos j).le),sub_mul]

lemma sheet_box (J : Band K.G) (u t) :
    R.sheet w j (J.profile u) 0 t =
      (R.compose w.emb).box J Set.univ (steps u j) (t * N j) := by
  change _ = R.mosaic _ _ _ _ _ _
  rw [sheet, show MeasureTheory.toMeasurable ω Set.univ = Set.univ from
    Set.eq_univ_of_univ_subset (MeasureTheory.subset_toMeasurable _ _),show tileDepth q 0 j = 0 by simp [tileDepth]]
  apply le_antisymm
  · exact R.mosaic_mono _ _ _ (all q) .univ .univ
      (fun _ hs => (sketch_profile J u (N_pos j).le hs).le) le_rfl .rfl (le_max_left ..)
  · exact R.mosaic_mono _ _ _ (all q) .univ .univ
      (fun _ hs => (sketch_profile J u (N_pos j).le hs).ge) le_rfl .rfl (le_max_left ..)

lemma sheet_through {K' : GField} (w' : Site K' q) (h : K ≤ K')
    (he : w'.emb.comp (GField.incl h) = w.emb)
    (x : StepProfile K.G) (d t : ℝ) (ξ : 𝓞 K') :
    (R.sheet w' j (x.comap (GField.res h)) d t).pull (inclMul h ξ) ≤ R.sheet w j x d t :=
  R.mosaic_through h he _ _ _ .univ _ ξ

open MeasureTheory

variable [O.OK]

lemma sheet_len (x d t) :
    (R.sheet w j x d t).len =
      ((snapped x (N j)).mass + tileDepth q d j * K.d * L q) * (max t 0 * N j) := by
  rw [sheet,R.mosaic_len _ _ _ (all q) .univ,area_sketch,vol_shell,
    max_mul_of_nonneg _ _ (N_pos j).le,zero_mul]
  simp

lemma sheet_shift (x) {d} (hd : 0 ≤ d) (t : ℝ) {δ : Digits} (hδ : 0 ≤ δ) :
    let P := (R.sheet w j x (d + δ q) t).pull (.mulLeft (δ.factor j : 𝓞 K))
    R.sheet w j x d t ≤ P ∧
      P.len ≤ (R.sheet w j x d t).len + K.d * L q * (max t 0 * N j) := by
  have lo : tileDepth q (δ q) j + tileDepth q d j ≤ tileDepth q (d + δ q) j := by
    rw [add_comm d]
    unfold tileDepth steps
    rw [add_div,add_mul]
    apply Nat.le_floor
    rw [Nat.cast_add]
    exact add_le_add (steps_le (div_nonneg (hδ q) (pos_log_prime q).le) j)
      (steps_le (div_nonneg hd (pos_log_prime q).le) j)
  have hi : tileDepth q (d + δ q) j ≤ tileDepth q (δ q) j + (tileDepth q d j + 1) := by
    rw [add_comm d,← add_assoc]
    exact tileDepth_add_le ..
  dsimp only
  unfold sheet
  constructor
  · refine (R.mosaic_shift w j _ _ δ _).symm.trans_le ?_
    apply Echo.pull_mono
    exact R.mosaic_mono _ _ _ (all q) .univ .univ (fun _ _ => le_rfl) lo .rfl (le_max_left ..)
  · refine (Echo.len_mono (Echo.pull_mono _ (R.mosaic_mono _ _ _ (all q) .univ .univ
      (fun _ _ => le_rfl) hi .rfl (le_max_left ..)))).trans ?_
    rw [R.mosaic_shift,R.mosaic_len _ _ _ (all q) .univ,R.mosaic_len _ _ _ (all q) .univ,
      max_mul_of_nonneg _ _ (N_pos j).le,zero_mul,vol_shell,show Module.finrank ℚ K = K.d from rfl]
    apply le_of_eq
    simp
    ring

variable [B.OK]

lemma sheet_vertical (d t) :
    R.sheet w j 0 d t = Echo.tap B.geo ((tile K q d).red j).toAddMonoidHom (max t 0 * N j) := by
  have ht := mul_nonneg (le_max_right t 0) (N_pos j).le
  have hs : Function.Surjective ((tile K q d).red j).toAddMonoidHom :=
    (tile K q d).surjective_red j
  apply Echo.eq_of_le_len
  · refine (Echo.le_tap_iff _ hs ht).mpr ⟨?_,R.sheet_bound w j 0 d t⟩
    refine R.mosaic_fits _ _ _ (all q) .univ hs ?_
    intro I i sub a ha _
    apply R.listen_fits hs
    intro z hz
    have e : sketch q (0 : StepProfile K.G) (N j) a = 0 := by
      classical
      ext
      simp [count_sketch _ _ (sub ha),weight]
    rw [e,word,Multiset.map_zero,Multiset.prod_zero,one_mul]
    refine Ideal.mem_of_dvd _ ?_
      (R.slot_kill (i.strip .univ _) ((Playable.nat_p q K).pow _))
    have m : z ∈ (tile K q d).ideal j := Ideal.Quotient.eq_zero_iff_mem.mp hz
    rw [tile_ideal,Ideal.mem_span_singleton] at m
    have dv := map_dvd (algebraMap (𝓞 K) (AinfOrder q K)) m
    rw [map_pow,map_natCast] at dv
    exact dv
  · rw [R.sheet_len,show snapped (0:StepProfile K.G) (N j) = 0 by ext; simp [snapped_apply],
      StepProfile.mass_zero,zero_add,
      ← (Echo.rep_tap hs ht).details.lon_eq,Em.state_c,lon_anchor,Bank.OK.physical]
    change _ * Real.log (Nat.card (OKMod K (tileModulus q d j))) ≤ _
    rw [OKMod.card,Nat.cast_pow,Real.log_pow]
    have e : (tileModulus q d j:ℕ) = q.val ^ tileDepth q d j := rfl
    rw [e,Nat.cast_pow,Real.log_pow,show Module.finrank ℚ K = K.d from rfl]
    unfold Mesh.L
    exact le_of_eq (by ring)

end Reed
end OAI.NumberTheory.Langlands.WeightMonodromy
