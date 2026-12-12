module

public import OAI.NumberTheory.Transcendence.Schanuel.GridAction.Lifts
public import OAI.NumberTheory.Transcendence.Schanuel.Microstates.Tightness

/-!
# Limits of grid displacements

Bounded differences of grid points admit limiting displacements by
compactness. Such pairs agree germwise at increasingly coarse scales.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GridAction

open Microstates Filter Topology

abbrev Deck (ι : Type) (n : ℕ) := Board n ι

variable {ι : Type} {n : ℕ} {A U : ℕ → Type}

def Same (x : Pairs A) : Prop := ∀ᶠ n in gridFilter, x.1 n = x.2 n

lemma Same.both (f : ∀ n, A n → U n) {x : Pairs A} (h : Same x) : Same (both f x) :=
  h.mono fun n => congrArg (f n)

def gap (x : Pairs (Deck ι)) (n : ℕ) : GridPoint ι := raw (x.1 n) - raw (x.2 n)

lemma post_gap (x : Pairs (Deck ι)) (n) :
    post (n+n) (gap x n) = x.1 n - x.2 n := by
  rw [gap, map_sub, post_raw, post_raw]

/-- Limiting value difference. -/
def Delta (x : Pairs (Deck ι)) (v : ι → ℂ) : Prop :=
  Tendsto (fun n => phys n (gap x n)) gridFilter (𝓝 v)

lemma delta_iff {x : Pairs (Deck ι)} {v} :
    Delta x v ↔ Tendsto (fun n => loc n (x.1 n) - loc n (x.2 n)) gridFilter (𝓝 v) := by
  simp only [Delta, gap, map_sub, loc]

lemma delta_iff_coord {x : Pairs (Deck ι)} {v} :
    Delta x v ↔ ∀ i,
      Tendsto (fun n => loc n (x.1 n) i - loc n (x.2 n) i) gridFilter (𝓝 (v i)) := by
  rw [delta_iff, tendsto_pi_nhds]; rfl

lemma loc_apply (x : ComplexDigits n ι) (m) (i) :
    loc m x i = (2 ^ m : ℝ)⁻¹ • (x i).value := by
  rw [loc_value]
  rfl

lemma Delta.precomp {κ : Type} (s : κ → ι)
    {x : Pairs (Deck ι)} {v} (h : Delta x v) :
    Delta (both (fun n (b : Deck ι n) => (b ∘ s : Deck κ n)) x) (v ∘ s) := by
  rw [delta_iff_coord] at h ⊢
  simp only [loc_apply] at h ⊢
  exact fun i => h (s i)

lemma delta_sum_iff {κ : Type} {x : Pairs (Deck (ι ⊕ κ))} {v} :
    Delta x v ↔
      Delta (both (fun n b => (ComplexDigits.binary (n+n) ι κ b).1) x) (v ∘ Sum.inl) ∧
      Delta (both (fun n b => (ComplexDigits.binary (n+n) ι κ b).2) x) (v ∘ Sum.inr) := by
  refine ⟨fun h => ⟨h.precomp _, h.precomp _⟩, ?_⟩
  simp only [delta_iff_coord, loc_apply]
  exact fun h => Sum.rec h.1 h.2

/-- Modular version. -/
def HasLift (x : Pairs (Deck ι)) (v : ι → ℂ) : Prop :=
  ∃ z : ℕ → GridPoint ι,
    Tendsto (fun n => phys n (z n)) gridFilter (𝓝 v) ∧
    ∀ᶠ n in gridFilter, post (n+n) (z n) = x.1 n - x.2 n

lemma Delta.drifts {x : Pairs (Deck ι)} {v} (h : Delta x v) : HasLift x v :=
  ⟨gap x, h, .of_forall (post_gap x)⟩

lemma delta_lift [Finite ι] :
    ∀ᶠ x in germ (Deck ι), ∀ v, HasLift x v → Delta x v := by
  have hn : Tendsto (fun n : ℕ => n+n-n) gridFilter atTop := by
    simp only [Nat.add_sub_cancel]
    exact (tendsto_id'.mpr filt_le)
  filter_upwards [straight hn (f := fun n (x : Deck ι n) => x)
    (.of_forall fun n => .equivalence (.refl _))] with x hx
  rintro v ⟨z,h,e⟩
  refine h.congr' ?_
  filter_upwards [hx z v h e] with n g
  exact congrArg _ g.symm

lemma HasLift.add {x y : Pairs (Deck ι)} {v w}
    (h : HasLift x v) (g : HasLift y w) : HasLift (x + y) (v + w) := by
  obtain ⟨a,h,e⟩ := h
  obtain ⟨b,g,f⟩ := g
  refine ⟨fun n => a n + b n, by simpa only [map_add] using h.add g, ?_⟩
  filter_upwards [e,f] with n i j
  rw [map_add, i, j]
  change _ = x.1 n + y.1 n - (x.2 n + y.2 n)
  abel

lemma HasLift.sub {x y : Pairs (Deck ι)} {v w}
    (h : HasLift x v) (g : HasLift y w) : HasLift (x - y) (v - w) := by
  obtain ⟨a,h,e⟩ := h
  obtain ⟨b,g,f⟩ := g
  refine ⟨fun n => a n - b n, by simpa only [map_sub] using h.sub g, ?_⟩
  filter_upwards [e,f] with n i j
  rw [map_sub, i, j]
  change _ = x.1 n - y.1 n - (x.2 n - y.2 n)
  abel

lemma Same.drifts {x : Pairs (Deck ι)} (h : Same x) : HasLift x 0 :=
  ⟨fun _ => 0, by simp, h.mono fun _ e => by rw [e, sub_self, map_zero]⟩

lemma tiny_post (t) (x : ComplexDigits (n-t) ι) : post (n+n) (raw x) = tiny n t ι x := by
  apply (ComplexDigits.bits ..).injective
  rw [post_bits]
  funext i
  cases i <;> simp [raw, ComplexDigits.bits_apply, tiny, Bits.place]

lemma lift_tiny {t} (h : Probe t)
    (x : Pairs (fun n => ComplexDigits (n-t n) ι)) :
    HasLift (both (fun n => tiny n (t n) ι) x) 0 := by
  refine ⟨fun n => raw (x.1 n) - raw (x.2 n),
    vanish_of_fits h.1 (.of_forall h.2) (.of_forall fun _ => fits_sub_raw _ _), ?_⟩
  exact .of_forall fun n => by
    rw [map_sub, tiny_post, tiny_post]
    rfl

section Coarse

lemma raw_injective : Function.Injective (raw : ComplexDigits n ι → _) :=
  Function.LeftInverse.injective post_raw

variable {a b : ℕ}

private lemma raw_split (h : n = a+b) (x : ComplexDigits n ι) (i) :
    raw x i = raw (ComplexDigits.chart a b h ι x).1 i +
      2^a * raw (ComplexDigits.chart a b h ι x).2 i := by
  suffices g : ∀ y : Bits n, (y.val : ℤ) =
      (Bits.chart a b h y).1.val + 2^a * (Bits.chart a b h y).2.val by
    cases i with
    | inl i => exact g (x i).1
    | inr i => exact g (x i).2
  intro y
  have e := Bits.chart_symm_val a b h (Bits.chart a b h y)
  rw [Equiv.symm_apply_apply] at e
  exact_mod_cast e

private lemma high_eq (h : n = a+b) (x y : ComplexDigits n ι) :
    (ComplexDigits.chart a b h ι x).2 = (ComplexDigits.chart a b h ι y).2 ↔
    raw (ComplexDigits.chart a b h ι x).1 - raw (ComplexDigits.chart a b h ι y).1 =
      raw x - raw y := by
  rw [← raw_injective.eq_iff, funext_iff, funext_iff]
  apply forall_congr'
  intro i
  rw [Pi.sub_apply, Pi.sub_apply, raw_split h x, raw_split h y]
  generalize raw (ComplexDigits.chart a b h ι x).2 i = s, raw (ComplexDigits.chart a b h ι y).2 i = t
  constructor
  · rintro rfl; ring
  · intro e
    apply mul_left_cancel₀ (show (2:ℤ)^a ≠ 0 by positivity)
    linear_combination -e

private lemma post_low (h : n = a+b) (x : ComplexDigits n ι) :
    post a (raw x) = (ComplexDigits.chart a b h ι x).1 := by
  apply (ComplexDigits.bits ..).injective
  rw [post_bits]
  have g (y : Bits n) :
      ((y.val : ℤ) : Bits a) = (Bits.chart a b h y).1 := by
    rw [Bits.chart_apply, Int.cast_natCast]
    exact (Bits.low_apply _ _).symm
  funext i
  cases i with
  | inl i => exact g (x i).1
  | inr i => exact g (x i).2

abbrev view {t : ℕ} (h : t ≤ n) (ι : Type) :=
  ComplexDigits.chart (n+t) (n-t) (show n+n = _ by omega) ι

lemma fits_of_coarse {x y : Deck ι n} {t} (h : t ≤ n)
    (he : coarse n t ι x = coarse n t ι y) :
    Fits (2^(n+t)) (raw x - raw y) := by
  change (view h ι x).2 = _ at he
  rw [← (high_eq _ x y).mp he]
  exact fits_sub_raw _ _

lemma delta_of_same (k : ℕ) {x : Pairs (Deck ι)}
    (he : Same (both (fun n => coarse n k ι) x)) :
    ∃ v, Delta x v := by
  apply converge_of_fits (z := gap x) (k := k)
  filter_upwards [he, eventually_large k] with n i j
  exact fits_of_coarse j i

lemma fair_coarse [Finite ι] {t} (h : t ≤ n) :
    Fair (coarse n t ι) :=
  (Fair.snd.comp (.equivalence (view h ι)) : Fair (fun x => (view h ι x).2))

lemma same_coarse [Finite ι] {t} (h : Probe t) :
    ∀ᶠ x in germ (Deck ι), ∀ v, Delta x v →
      Same (both (fun n => coarse n (t n) ι) x) := by
  let f (n) (a : Deck ι n) := (view (h.2 n) ι a).1
  have w : Tendsto (fun n => n + t n - n) gridFilter atTop := by
    simpa using h.1
  filter_upwards [straight w (f := f)
    (.of_forall fun _ => Fair.fst.comp (.equivalence _))] with x hx
  intro v hv
  have eq (n) : post (n + t n) (gap x n) = f n (x.1 n) - f n (x.2 n) := by
    unfold f view
    rw [gap, map_sub, ← post_low, ← post_low]
  exact (hx (gap x) v hv (.of_forall eq)).mono fun n g =>
    show (view (h.2 n) ι _).2 = _ from (high_eq _ _ _).mpr g

end Coarse

section Zoom

variable [∀ n, Alphabet (A n)]

/-- Replace "has delta" by "coarse agrees at some growing radius". -/
lemma zoom (b : ∀ n, A n → Deck ι n) (u : ∀ n, A n → U n)
    (P : ∀ n, ℕ → A n → A n → Prop)
    (h : ∀ᶠ x in germ A, Same (both u x) → ∀ v, Delta (both b x) v →
      ∀ k, ∀ᶠ n in gridFilter, P n k (x.1 n) (x.2 n)) :
    ∃ t, Probe t ∧
      ∀ᶠ x in germ A, Same (both u x) →
        Same (both (fun n => coarse n (t n) ι) (both b x)) →
        ∀ᶠ n in gridFilter, P n (t n) (x.1 n) (x.2 n) := by
  let Q n k x y := u n x = u n y →
    coarse n k ι (b n x) = coarse n k ι (b n y) → P n k x y
  have w : ∀ᶠ x in germ A, ∀ k, ∀ᶠ n in gridFilter, Q n k (x.1 n) (x.2 n) := by
    filter_upwards [h] with x hx k
    refine Ultrafilter.eventually_imp.mpr fun hu => Ultrafilter.eventually_imp.mpr fun he => ?_
    obtain ⟨v,hv⟩ := delta_of_same k (x := both b x) he
    exact hx hu v hv k
  obtain ⟨t,ht,hle,g⟩ := slow_germ (P := Q) w
  refine ⟨t,⟨ht,hle⟩,g.mono fun x gx hu he => ?_⟩
  exact (gx.and (hu.and he)).mono fun _ q => q.1 q.2.1 q.2.2

lemma zoom_agree {B : ℕ → Type}
    (b : ∀ n, A n → Deck ι n) (u : ∀ n, A n → U n) (g : ∀ n, A n → B n)
    (h : ∀ᶠ x in germ A, Same (both u x) → ∀ v, Delta (both b x) v → Same (both g x)) :
    ∃ t, Probe t ∧
      ∀ᶠ x in germ A, Same (both u x) →
        Same (both (fun n => coarse n (t n) ι) (both b x)) → Same (both g x) :=
  zoom b u (fun n _ x y => g n x = g n y) (h.mono fun _ h i v d _ => h i v d)

open scoped Alphabet

/-- Quantize a statistic with vanishing variation (in physical units).
Produces a hint with vanishing error even relative to a tiny block.
Germwise on pairs with delta and equal hot control `u`, the hint agrees. -/
lemma hint [Finite ι] (b : ∀ n, A n → Deck ι n) (hb : ∀ n, Fair (b n))
    (u : ∀ n, A n → U n) (g : ∀ n, A n → GridPoint ι)
    (h : ∀ᶠ x in germ A, Same (both u x) → ∀ v, Delta (both b x) v →
      Tendsto (fun n => phys n (g n (x.1 n) - g n (x.2 n))) gridFilter (𝓝 0)) :
    ∃ t r, ∃ (d : ∀ n, A n → GridPoint ι), Probe t ∧ SmallBoundary (fun n => n-t n) r ∧
      (∀ᶠ n in gridFilter, ∀ x, Fits (r n) (g n x - d n x)) ∧
      ∀ᶠ x in germ A, Same (both u x) → ∀ v, Delta (both b x) v → Same (both d x) := by
  obtain ⟨s,hs,p,w⟩ := zoom b u
    (fun n k x y => Fits (2 ^ (n-k)) (g n x - g n y))
    (h.mono fun x hx i v d => fits_of_tendsto_zero (hx i v d))
  let key n x := (p.mark n x, u n x, coarse n (s n) ι (b n x))
  let rep n x := Function.invFun (key n) (key n x)
  refine ⟨fun n => s n / 2, fun n => 2 ^ (n - s n),
    fun n x => g n (rep n x), ⟨?_, fun n => (Nat.div_le_self ..).trans (hs.2 n)⟩, ?_, ?_, ?_⟩
  · refine tendsto_atTop.2 fun k => ?_
    filter_upwards [hs.1.eventually (eventually_ge_atTop (k*2))] with n hn
    exact (Nat.le_div_iff_mul_le (by decide)).mpr hn
  · refine SmallBoundary.pow (tendsto_atTop.2 fun k => ?_)
    filter_upwards [hs.1.eventually (eventually_ge_atTop (k*2))] with n hn
    have : k*2 ≤ s n := hn
    have := hs.2 n
    change k ≤ n - s n / 2 - (n - s n)
    omega
  · apply forall_gridFilter
    intro x
    let y n := rep n (x n)
    have e (n) : key n (x n) = key n (y n) :=
      (Function.invFun_eq ⟨x n,rfl⟩).symm
    exact w (x,y)
      (.of_forall fun n => congrArg Prod.fst (e n))
      (.of_forall fun n => congrArg (fun z => z.2.1) (e n))
      (.of_forall fun n => congrArg (fun z => z.2.2) (e n))
  · filter_upwards [p.agree, germ_pull b hb (same_coarse hs)] with x m c i v d
    unfold Same
    filter_upwards [m, i, c v d] with n m i c
    have e : key n (x.1 n) = key n (x.2 n) :=
      Prod.ext m (Prod.ext i c)
    exact congrArg (fun z => g n (Function.invFun (key n) z)) e

end Zoom

lemma deslow (P : ℕ → ℕ → Prop)
    (h : ∀ t, Probe t → ∀ᶠ n in gridFilter, P n (t n)) :
    ∃ k, ∀ᶠ n in gridFilter, P n k := by
  by_contra! g
  obtain ⟨t,ht,hle,w⟩ := slow (fun n k => ¬ P n k) g
  exact ((h t ⟨ht,hle⟩).and w).exists.elim fun _ ⟨a,e⟩ => e a

lemma coarse_cost [Finite ι] [∀ n, Alphabet (A n)]
    (b : ∀ n, A n → Deck ι n) (hb : ∀ n, Fair (b n))
    (f : ∀ n, A n → U n)
    (h : ∀ᶠ x in germ A, Same (both f x) → ∃ v, Delta (both b x) v) :
    ∃ C, ∀ᶠ n in gridFilter,
      shannon (fun a => (f n a, coarse n 0 ι (b n a))) - shannon (f n) ≤ C := by
  let g n k a := coarse n k ι (b n a)
  let joint n k a := (f n a, g n k a)
  have slim t (ht : Probe t) :
      ∀ᶠ n in gridFilter, shannon (joint n (t n)) - shannon (f n) ≤ 1 := by
    apply Tendsto.eventually (cost_of_germ f (fun n => g n (t n)) ?_) (ge_mem_nhds zero_lt_one)
    filter_upwards [h, germ_pull b hb (same_coarse ht)] with x hx cx i
    obtain ⟨v,hv⟩ := hx i
    exact cx v hv
  obtain ⟨k,hk⟩ := deslow (fun n k => shannon (joint n k) - shannon (f n) ≤ 1) slim
  use 1 + width (ComplexDigits k ι)
  filter_upwards [eventually_large k, hk] with n hn en
  let c := ComplexDigits.chart k (n-k) (show n-0 = _ by omega) ι
  have tall a : (c (g n 0 a)).2 = g n k a := by
    funext i
    apply Prod.ext
    · exact Bits.cut_cut _ _ (b n a i).1 (by omega)
    · exact Bits.cut_cut _ _ (b n a i).2 (by omega)
  let extra a := (c (g n 0 a)).1
  have ref : Refines (fun a => (joint n k a, extra a)) (joint n 0) := by
    intro a b e
    have hg : g n 0 a = g n 0 b := c.injective
      (Prod.ext (congrArg Prod.snd e) (by
        rw [tall,tall]; exact congrArg (fun z => z.1.2) e))
    exact Prod.ext (congrArg (fun z => z.1.1) e) hg
  apply sub_le_iff_le_add'.mpr
  rw [← add_assoc]
  exact (shannon_mono ref).trans
    ((shannon_pair_le _ _).trans
      (add_le_add (sub_le_iff_le_add'.mp en) (shannon_le_target _)))

end OAI.NumberTheory.Transcendence.Schanuel.GridAction
