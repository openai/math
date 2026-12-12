module

public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Lyndon
import Mathlib.RingTheory.Nakayama
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Spanning by Hoffman words

We finish the confluence argument based on Minoru Hirose,
*Confluence relations, Hoffman basis over ℤ_(2), and the
Deligne–Drinfeld conjecture*, arXiv:2610.23719.
The induction counts odd entries in an arbitrary positive index.
The excess condition and gap condition in our combinatorial
reduction ensure a strict improvement for all terms not yet
Hoffman (after an integral shuffle regularization and duality).

We also set up some convenient combinatorics for later use.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves

variable {A : Words ℂ Bool}

theorem IsKZ.replicate (h : IsKZ A) (b : Bool) {k : ℕ} (hk : k ≠ 0) :
    A (List.replicate k b) = 0 := by
  have hf := h.factorial_mul_replicate b k
  rw [h.letter, zero_pow hk] at hf
  exact (mul_eq_zero.mp hf).resolve_left (by exact_mod_cast k.factorial_ne_zero)

/-- Sign changes cost nothing over the integers. -/
theorem sign_mem {R : Type*} [CommRing R] [Algebra R ℂ]
    {S : Submodule R ℂ} {z : ℂ} (n : ℕ) :
    (-1)^n * z ∈ S ↔ z ∈ S := by
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ] using ih

/-! ## Words with gaps -/

namespace Gap
variable {α : Type*} {a b : α} {u v : List α}

@[simp] theorem cons_iff :
    Gap a (b :: v) ↔ Gap a v ∧ (b = a → v.head? ≠ some a) := by
  rw [Gap,List.isChain_cons]
  simp only [Option.mem_def]
  grind

theorem append_iff :
    Gap a (u ++ v) ↔ Gap a u ∧ Gap a v ∧ (u.getLast? = some a → v.head? ≠ some a) := by
  unfold Gap
  rw [List.isChain_append]
  simp only [Option.mem_def]
  grind

theorem left (h : Gap a (u ++ v)) : Gap a u := (append_iff.mp h).1
theorem right (h : Gap a (u ++ v)) : Gap a v := (append_iff.mp h).2.1

@[simp] theorem singleton : Gap a [b] := List.isChain_singleton _

@[simp] theorem reverse_iff : Gap a v.reverse ↔ Gap a v := by
  unfold Gap
  rw [List.isChain_reverse]
  exact ⟨List.IsChain.imp (fun _ _ h x y => h y x), List.IsChain.imp (fun _ _ h x y => h y x)⟩

theorem map_iff {β : Type*} {c : β} {f : α → β} (hf : ∀ x, f x = c ↔ x = a) :
    Gap c (v.map f) ↔ Gap a v := by
  simp [Gap,List.isChain_map,hf]

end Gap

variable {w v : List Bool}

def Spaced (w : List Bool) : Prop := Gap true (true :: w)

@[simp] theorem spaced_nil : Spaced [] := Gap.singleton

theorem spaced_block (k : ℕ) (w : List Bool) :
    Spaced (List.replicate k false ++ true :: w) ↔ k ≠ 0 ∧ Spaced w := by
  have gap (k : ℕ) : Gap true (List.replicate k false ++ true :: w) ↔ Spaced w := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.cons_append,Gap.cons_iff,ih]; simp
  rw [Spaced,Gap.cons_iff,gap]
  cases k <;> simp [List.replicate_succ]

theorem spaced_code (s : List ℕ) :
    Spaced (code s) ↔ ∀ k ∈ s, 2 ≤ k := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s k ih =>
    rw [code_append,code_singleton,List.append_assoc,List.singleton_append,spaced_block,ih]
    rw [show k - 1 ≠ 0 ↔ 2 ≤ k by omega]
    simp [and_comm, or_imp, forall_and]

def EndGap (w : List Bool) : Prop := Gap false (w ++ [false])

@[simp] theorem endGap_true : EndGap (true :: w) ↔ EndGap w := by
  simp [EndGap]

theorem EndGap.dual_spaced (h : EndGap w) : Spaced (dual w) := by
  change Gap false _ at h
  replace h := (Gap.map_iff (f := Bool.not) (c := true) (by simp)).mpr
    (Gap.reverse_iff.mpr h)
  simpa [Spaced,dual] using h

@[simp] theorem dual_length (w : List Bool) : (dual w).length = w.length := by simp [dual]

theorem dual_end (h : w.head? ≠ some true) : (dual w).getLast? ≠ some false := by
  simpa [dual,Option.map_eq_some_iff]

theorem count_target {α : Type*} [DecidableEq α] (w : List α)
    {a : α} {f : α → Bool} {b : Bool} (hf : ∀ x, f x = b ↔ x = a) :
    (w.map f).count b = w.count a := by
  induction w <;> simp [List.count_cons, *]

@[simp] theorem dual_depth (w : List Bool) : (dual w).count true = w.count false := by
  rw [dual,count_target _ (a := false) (by simp),List.count_reverse]

private theorem run (b : Bool) (w : List Bool) :
    ∃ k v, w = List.replicate k b ++ v ∧ v.head? ≠ some b := by
  induction w with
  | nil => exact ⟨0,[],rfl,by simp⟩
  | cons a w ih =>
    by_cases h : a = b
    · subst a
      obtain ⟨k,v,rfl,hv⟩ := ih
      exact ⟨k+1,v,rfl,hv⟩
    · exact ⟨0,_,rfl,by simpa⟩

theorem exists_code (h : w.getLast? ≠ some false) :
    ∃ s, (∀ k ∈ s, 0 < k) ∧ code s = w := by
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    obtain ⟨k,v,rfl,hv⟩ := run false w
    cases v with
    | nil =>
      cases k with
      | zero => exact ⟨[],by simp,rfl⟩
      | succ k => simp [List.replicate_succ'] at h
    | cons b v =>
      simp at hv
      subst b
      have lt : v.length < (List.replicate k false ++ true :: v).length := by simp; omega
      obtain ⟨s,hs,rfl⟩ := ih v lt (fun e => h (by simp [List.getLast?_cons,e]))
      exact ⟨s ++ [k+1],by simpa [or_imp,forall_and],by simp [code_append,code_singleton]⟩

/-! ## Integral regularization -/

theorem EndGap.insert_true {p : List Bool} (h : EndGap (p ++ v)) :
    EndGap (p ++ true :: v) := by
  rw [EndGap,List.append_assoc,Gap.append_iff] at h ⊢
  exact ⟨h.1, by simpa using h.2.1, by simp⟩

private theorem endGap_shuffle {v w p : List Bool} {k : ℕ}
    (hw : w ∈ shuffles (List.replicate k true) v) (h : EndGap (p ++ v)) :
    EndGap (p ++ w) := by
  induction k generalizing v w p with
  | zero => simp at hw; rwa [hw]
  | succ k ih =>
    rw [List.replicate_succ] at hw
    induction v generalizing w p with
    | nil =>
      simp at hw; subst w
      exact (ih (by simp) h).insert_true
    | cons a v ih' =>
      rw [shuffles_cons_cons] at hw
      rcases List.mem_append.mp hw with h'|h'
      · obtain ⟨_,hz,rfl⟩ := List.mem_map.mp h'
        exact (ih hz h).insert_true
      · obtain ⟨_,hz,rfl⟩ := List.mem_map.mp h'
        simpa using ih' (p := p ++ [a]) hz (by simpa)

theorem endGap_prepend (k : ℕ) : EndGap (List.replicate k true ++ w) ↔ EndGap w := by
  induction k <;> simp [List.replicate_succ, *]

/-- Regularize leading Y's without introducing denominators; retain
any end-gap constraint. -/
theorem regularize (ha : IsKZ A) (S : Submodule ℤ ℂ) (w : List Bool)
    (hs : ∀ v : List Bool, v.head? ≠ some true →
      v.length = w.length → v.count false = w.count false →
      (EndGap w → EndGap v) → A v ∈ S) :
    A w ∈ S := by
  let r := fun k => List.replicate k true
  let P (v : List Bool) :=
    v.length = w.length ∧ v.count false = w.count false ∧ (EndGap w → EndGap v)
  suffices ∀ (k : ℕ) (v : List Bool), v.head? ≠ some true → P (r k ++ v) → A (r k ++ v) ∈ S by
    obtain ⟨k,v,e,hv⟩ := run true w
    rw [e]; exact this k v hv (by rw [← e]; exact ⟨rfl,rfl,id⟩)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro v hv hp
    by_cases hk : k = 0
    · subst k; exact hs v hv hp.1 hp.2.1 hp.2.2
    cases v with
    | nil => simp [r, ha.replicate true hk]
    | cons a v =>
      have aux (i : ℕ) (hi : i ≤ k) :
          shuffleSum (fun t => A (r i ++ t)) (r (k-i)) (a :: v) ∈ S := by
        induction i with
        | zero =>
          simp [r,ha.shuffle,ha.replicate true hk]
        | succ i hi' =>
          have hh := hi' (by omega)
          have hside : shuffleSum (fun t => A (r i ++ a :: t)) (r (k-i)) v ∈ S := by
            apply shuffleSum_mem
            intro t ht
            refine ih i hi (a :: t) hv ?_
            have hl := length_of_mem_shuffles ht
            have hc := (perm_of_mem_shuffles ht).count_eq false
            simp [P,r,List.count_cons,List.count_replicate,endGap_prepend] at hl hc hp ⊢
            exact ⟨by omega, by omega, fun h => endGap_shuffle (p := [a]) ht (hp.2.2 h)⟩
          have er : r (k-i) = true :: r (k-(i+1)) := by
            rw [show k-i=k-(i+1)+1 by omega]; rfl
          rw [er,shuffleSum_cons_cons] at hh
          rw [er] at hside
          rw [show r (i+1) = r i ++ [true] from List.replicate_succ']
          simp only [List.append_assoc,List.singleton_append]
          exact (S.add_mem_iff_left hside).mp hh
      simpa [r] using aux k le_rfl

theorem mem_of_codes (ha : IsKZ A) (S : Submodule ℤ ℂ) (w : List Bool)
    (hs : ∀ s : List ℕ, (∀ k ∈ s, 0 < k) →
      s.sum = w.length → s.length = w.count false →
      (EndGap w → ∀ k ∈ s, 2 ≤ k) → A (code s) ∈ S) :
    A w ∈ S := by
  refine regularize ha S w fun v hv hl hc hg => ?_
  obtain ⟨s,pos,e⟩ := exists_code (dual_end hv)
  rw [ha.duality,sign_mem,← e]
  apply hs s pos
  · rw [← code_length pos,e,dual_length,hl]
  · rw [← code_count_true,e,dual_depth,hc]
  · intro hw; rw [← spaced_code,e]; exact (hg hw).dual_spaced

/-! ## Hoffman words -/

def symbol (w : List Bool) := code (digits w)

@[simp] theorem symbol_nil : symbol [] = [] := rfl

@[simp] theorem symbol_length (w : List Bool) : (symbol w).length = weight w :=
  code_length (admissible_digits w).1

theorem symbol_append (w v : List Bool) : symbol (w ++ v) = symbol v ++ symbol w := by
  simp [symbol,code_append]

theorem symbol_spaced (w : List Bool) : Spaced (symbol w) := by
  rw [symbol,spaced_code]
  intro k hk
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hk
  exact digit_ge b

theorem symbol_end (w : List Bool) : (symbol w).getLast? ≠ some false := code_end _

theorem IsKZ.symbol_value (ha : IsKZ A) (w : List Bool) :
    A (symbol w) = (-1)^w.length * hoffman w := by
  simpa [symbol,hoffman] using ha.mzv (admissible_digits w)

open Confluence

private theorem excess_test {s : List ℕ} (hs : ∀ k ∈ s, 2 ≤ k) :
    2 * s.length + odds s ≤ s.sum ∧
    (s.sum = 2 * s.length + odds s → ∃ w, digits w = s) := by
  induction s with
  | nil => exact ⟨le_rfl,fun _ => ⟨[],rfl⟩⟩
  | cons k s ih =>
    simp at hs
    obtain ⟨hb,he⟩ := ih hs.2
    rw [List.length_cons,List.sum_cons,odds_cons]
    refine ⟨by omega, fun h => ?_⟩
    obtain ⟨w,rfl⟩ := he (by omega)
    rcases show k = 2 ∨ k = 3 by omega with rfl|rfl
    · exact ⟨true :: w,rfl⟩
    · exact ⟨false :: w,rfl⟩

private theorem good_gap {w : W} {i n k : ℕ} (h : Good i n k w) :
    EndGap (w.map merge) := by
  rw [EndGap,Gap.append_iff,Gap.map_iff merge_false]
  exact ⟨h.gap,Gap.singleton,fun e => (endOK_merge.mpr h.legal.ok e).elim⟩

/-- Hoffman spanning modulo twice the lattice. -/
theorem span_mod_two (ha : IsKZ A) (n : ℕ) (S : Submodule ℤ ℂ)
    (he : evenSpace A n ≤ S)
    (hsym : ∀ w, weight w = n → A (symbol w) ∈ S) :
    coeffSpace ℤ A n ≤ S := by
  suffices ∀ s : List ℕ, (∀ k ∈ s, 0 < k) → s.sum = n → A (code s) ∈ S by
    rw [coeffSpace,Submodule.span_le]
    rintro _ ⟨w,hw,rfl⟩
    exact mem_of_codes ha S w fun s hs hn _ _ => this s hs (hn.trans hw)
  intro s
  induction s using (measure odds).wf.induction with
  | h s ih =>
    rintro hs rfl
    refine code_reduction ha hs S he fun w hw =>
      mem_of_codes ha S _ fun t ht htn htl hg => ?_
    rw [List.length_map,hw.len] at htn
    rw [count_target w merge_false] at htl
    by_cases lt : odds t < odds s
    · exact ih t lt ht htn
    have hx := hw.excess
    obtain ⟨hb,heq⟩ := excess_test (hg (good_gap hw))
    obtain ⟨v,rfl⟩ := heq (by omega)
    exact hsym v htn

variable (E : Type*) [Field E] [Algebra E ℂ]

theorem IsKZ.hoffman_mem (ha : IsKZ A) (w : List Bool) :
    hoffman w ∈ coeffSpace E A (weight w) := by
  rw [← sign_mem w.length, ← ha.symbol_value]
  exact coeff_mem (symbol_length _)

open scoped Pointwise in
theorem IsKZ.spanning (ha : IsKZ A) (n : ℕ) :
    coeffSpace E A n = hoffSpan E n := by
  apply le_antisymm
  · have fg : (coeffSpace ℤ A n).FG := Submodule.fg_span ((length_eq_finite Bool n).image _)
    let S := (hoffSpan E n).restrictScalars ℤ
    have h : coeffSpace ℤ A n ≤ S ⊔ evenSpace A n := by
      refine span_mod_two ha n _ le_sup_right (fun w hw => ?_)
      apply Submodule.mem_sup_left
      change A (symbol w) ∈ hoffSpan E n
      rw [ha.symbol_value,sign_mem,←hw]
      exact mem_hoffSpan _
    obtain ⟨r,hr,hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup fg le_rfl h
    have hr0 : (r:E) ≠ 0 := by
      rw [Ideal.mem_span_singleton] at hr
      intro e
      apply_fun algebraMap E ℂ at e
      simp at e
      omega
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    apply ((hoffSpan E n).smul_mem_iff hr0).mp
    rw [Int.cast_smul_eq_zsmul]
    exact hr' ((Submodule.mem_smul_pointwise_iff_exists ..).mpr ⟨_,coeff_mem hw,rfl⟩)
  · rw [hoffSpan,Submodule.span_le]
    rintro _ ⟨⟨w,rfl⟩,rfl⟩
    exact ha.hoffman_mem E w

theorem IsKZ.space (ha : IsKZ A) (n : ℕ) :
    mzvSpace E n = hoffSpan E n := by
  apply le_antisymm
  · rw [mzvSpace, ← ha.spanning E, Submodule.span_le]
    rintro _ ⟨s,hs,rfl,rfl⟩
    exact (sign_mem s.length).mp (by
      rw [← ha.mzv hs]
      exact coeff_mem (code_length hs.1))
  · rw [hoffSpan, Submodule.span_le]
    rintro _ ⟨⟨w,rfl⟩,rfl⟩
    exact mzv_mem_space _ (admissible_digits w)

/-! ## The generators -/

/-- Length grading on the symbol side is weight on the digit side. -/
def degLy (l : Ly) : ℕ := weight l.1

theorem degLy_ge (l : Ly) : 2 ≤ degLy l := weight_ge_two l.2.1

def Several (l : Ly) : Prop := 2 ≤ l.1.count false

open scoped Classical in
/-- The modified family of symbols, using ordinary zeta for the Lyndon
words with fewer than two 3's. -/
def modified (l : Ly) : List Bool :=
  if Several l then symbol l.1 else code [degLy l]

theorem modified_single {l : Ly} (h : ¬Several l) : modified l = code [degLy l] := ite_eq_right h

theorem modified_several {l : Ly} (h : Several l) : modified l = symbol l.1 := ite_eq_left h

theorem modified_length (l : Ly) : (modified l).length = degLy l := by
  have := degLy_ge l
  unfold modified
  split
  · exact symbol_length _
  · simp [code_singleton]; omega

@[simp] theorem degLy_two : degLy twoLetter = 2 := rfl

@[simp] theorem not_several_two : ¬Several twoLetter := by simp [Several,twoLetter]

theorem modified_two : modified twoLetter = [false,true] := by
  rw [modified_single not_several_two]; rfl

@[simp] theorem degLy_oneThree (k : ℕ) : degLy (oneThree k) = 2*k+3 := singleThree_weight k

@[simp] theorem not_several_oneThree (k : ℕ) : ¬Several (oneThree k) := by
  simp [Several,oneThree]

theorem IsKZ.zeta_single (ha : IsKZ A) {k : ℕ} (hk : 2 ≤ k) :
    A (code [k]) = -riemannZeta k := by
  rw [ha.mzv (admissible_singleton.mpr hk), mzv_singleton hk]; simp

theorem IsKZ.digit_two (ha : IsKZ A) :
    A [false,true] = -((Real.pi : ℂ)^2 / 6) := by
  change A (code [2]) = _
  rw [ha.zeta_single le_rfl,Nat.cast_ofNat,riemannZeta_two]

theorem IsKZ.generator_eq (ha : IsKZ A) (i : Option (ℕ ⊕ Multi)) :
    ∃ c : ℤ, c ≠ 0 ∧ generators i = c • A (modified (generatorLy i)) := by
  match i with
  | none =>
    refine ⟨-6,by decide,?_⟩
    rw [generators,generatorLy,modified_two,ha.digit_two,zsmul_eq_mul]
    push_cast; ring
  | some (.inl k) =>
    refine ⟨-1,by decide,?_⟩
    rw [generators,genS,generatorLy,modified_single (not_several_oneThree k),
      ha.zeta_single (degLy_ge _),degLy_oneThree]
    push_cast
    simp
  | some (.inr w) =>
    have hs : Several w.ly := w.2.2
    refine ⟨(-1)^w.1.length, by simp, ?_⟩
    rw [generators,genS,generatorLy,modified_several hs,ha.symbol_value,
      zsmul_eq_mul,Multi.ly]
    push_cast
    rw [← mul_assoc,← mul_pow]; simp

theorem IsKZ.hoffSpans (ha : IsKZ A) : HoffSpans E where
  one := by rw [← ha.spanning E]; exact ha.one_mem
  mul := by
    intros
    rw [← ha.spanning E] at *
    exact ha.mul_mem ‹_› ‹_›
  space := ha.space E
  gen i := by
    obtain ⟨_,_,he⟩ := ha.generator_eq i
    rw [he, ← ha.spanning E]
    exact Submodule.smul_of_tower_mem _ _
      (coeff_mem ((modified_length _).trans (weight_generatorLy _)))

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
