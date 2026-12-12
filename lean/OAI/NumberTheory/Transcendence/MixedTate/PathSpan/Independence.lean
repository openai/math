module

public import OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Transport
public import OAI.NumberTheory.Transcendence.Curves.Paths.BasisSpec
import OAI.NumberTheory.Transcendence.Curves.Integrals.Pole

/-!
# Independence by loop translations

We use monodromy commutator loops to translate highest critical coefficients;
a triangular density induction then proves that the functions in our record
are algebraically independent.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.PathSpan

open Curves Curves.Series
open MvPolynomial (aeval)
open scoped ComplexConjugate

namespace Mono

/-- Move in one coordinate, allowed to perturb higher-ranked ones. -/
def CanMove {ι X : Type} (rank : ι → ℕ) (sample : X → ι → ℂ) (i : ι) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ x, ∃ y, sample y i = sample x i + c ∧
    ∀ j ≠ i, rank j ≤ rank i → sample y j = sample x j

lemma triangular {ι X : Type} [Fintype ι] (rank : ι → ℕ) (sample : X → ι → ℂ) (x : X)
    (move : ∀ i, CanMove rank sample i)
    (p : MvPolynomial ι ℂ) (h : ∀ x, aeval (sample x) p = 0)
    (t : ι → ℂ) : aeval t p = 0 := by
  classical
  suffices ∀ s : Finset ι,
      (∀ x u, (∀ i ∈ s, sample x i = u i) → aeval u p = 0) → aeval t p = 0 by
    apply this .univ
    intro x u e
    rw [← funext (fun i => e i (Finset.mem_univ _))]
    exact h _
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with rfl|hne
    · exact hs x t (by simp)
    obtain ⟨i,hi,max⟩ := s.exists_max_image rank hne
    obtain ⟨c,hc,jump⟩ := move i
    apply ih _ (Finset.erase_ssubset hi)
    intro y u e
    let z (n : ℕ) := sample y i + n*c
    have grid (n : ℕ) : ∃ w, sample w i = z n ∧
        ∀ j ∈ s.erase i, sample w j = u j := by
      induction n with
      | zero => exact ⟨y,by simp [z],e⟩
      | succ n ih =>
        obtain ⟨v,hv,f⟩ := ih
        obtain ⟨w,hw,g⟩ := jump v
        refine ⟨w, by simp [z,hw,hv,add_mul,add_assoc], fun j hj => ?_⟩
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
        rw [g j ne (max j mem), f j hj]
    let q := aeval (fun j => if j=i then Polynomial.X else Polynomial.C (u j)) p
    have eval (b : ℂ) : q.eval b = aeval (Function.update u i b) p := by
      rw [← Polynomial.coe_aeval_eq_eval]
      unfold q
      rw [← AlgHom.comp_apply]
      congr 1
      ext j
      by_cases e : j=i <;> simp [e]
    have zero : q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have inj : Function.Injective z := by
        intro n m h
        simpa [z,hc] using h
      apply (Set.infinite_range_of_injective inj).mono
      rintro _ ⟨n,rfl⟩
      change q.eval _ = 0
      rw [eval]
      obtain ⟨w,hw,f⟩ := grid n
      apply hs w
      intro j hj
      by_cases ne : j = i
      · simp [ne,hw]
      · rw [Function.update_of_ne ne]
        exact f _ (Finset.mem_erase.mpr ⟨ne,hj⟩)
    simpa [zero] using (eval (u i)).symm

abbrev Loop := πpath base base

variable {L : ℕ}

def Leading (L : ℕ) (γ : Loop) (d : ℕ) (l : List Bool) : Prop :=
  (hol L γ - 1).OrderGE d ∧ (hol L γ - 1 : Book L) l ≠ 0

section Brackets

lemma around [FreeLine] (h : 1 ≤ L) (b : Bool) :
    ∃ γ : Loop, ∀ a, (hol L γ - 1 : Book L) [a] = if a=b then tatePeriod else 0 := by
  obtain ⟨paths,hp⟩ := exists_normal_pole_basis standard
  refine ⟨paths.gen base b, fun a => ?_⟩
  rw [Series.sub_apply,hol,poleHolonomy,holonomy_apply _ _ (show
    (Bound.fin L).Allows [a].length from h)]
  simp [hp]

lemma hol_order (γ : Loop) : (hol L γ - 1).OrderGE 1 := by
  rw [orderGE_one,map_sub,aug_hol,map_one,sub_self]

def bracket (γ δ : Loop) : Loop :=
  (γ.trans δ).symm.trans (δ.trans γ)

lemma hol_bracket (γ δ : Loop) :
    hol L (bracket γ δ) - 1 =
      ((hol L γ - 1)*(hol L δ - 1) - (hol L δ - 1)*(hol L γ - 1)) *
        hol L ((γ.trans δ).symm) := by
  have e : (hol L γ - 1)*(hol L δ - 1) - (hol L δ - 1)*(hol L γ - 1) =
      hol L (δ.trans γ) - hol L (γ.trans δ) := by
    simp only [mul_sub,sub_mul,mul_one,one_mul,hol_trans]; abel
  rw [e,sub_mul,← hol_trans,← hol_trans]
  simp [bracket]

lemma nested [FreeLine] (m : ℕ) (hm : m+1 ≤ L) :
    ∃ γ, Leading L γ (m+1) (true :: List.replicate m false) := by
  induction m with
  | zero =>
    obtain ⟨γ,h⟩ := around hm true
    refine ⟨γ,hol_order γ,?_⟩
    rw [List.replicate_zero,h,ite_eq_left rfl]
    exact tatePeriod_ne_zero
  | succ m ih =>
    obtain ⟨γ,h,nonzero⟩ := ih (by omega)
    obtain ⟨δ,g⟩ := around (show 1 ≤ L by omega) false
    refine ⟨bracket γ δ, ?_⟩
    rw [Leading,hol_bracket]
    have h1 := h.mul (hol_order δ)
    have h2 := (hol_order δ).mul h
    rw [add_comm 1] at h2
    let l := true :: List.replicate (m+1) false
    have len : l.length = m+1+1 := by simp [l]
    replace h1 := h1.sub h2
    refine ⟨h1.mul_right _, ?_⟩
    rw [← len] at h1
    rw [h1.leading_mul_right,aug_hol,mul_one,Series.sub_apply]
    have e : l = (true :: List.replicate m false) ++ [false] := by
      simp [l,List.replicate_add]
    have ok : (Bound.fin L).Allows l.length := len.symm ▸ hm
    rw [e,OrderGE.mul_append (by simpa) (hol_order δ) (by rwa [← e]),
      ← e,show l = [true] ++ List.replicate (m+1) false from rfl,
      OrderGE.mul_append (hol_order δ) (by simpa) ok,
      g,g,ite_eq_left rfl,ite_eq_right (by decide),zero_mul,sub_zero]
    exact mul_ne_zero nonzero tatePeriod_ne_zero

end Brackets

variable (A : Atlas L) (h : 1 ≤ L) (m : ℕ)

def rank : Fiber m → ℕ
  | .inl _ => 1
  | .inr k => k.val+2

def sample (h : 1 ≤ L) (m : ℕ) (x : Loop × Loop) : Fiber m → ℂ :=
  (model A).samplePoint h m x.1 x.2

lemma single_diff (γ ε : Loop) (b : Bool) :
    input L (γ.trans ε) (one h b) - input L γ (one h b) =
    (hol L ε - 1 : Book L) [b] := by
  rw [input,input,Series.coeff_eq,Series.coeff_eq,one,hol_trans,mul_single_letter,
    aug_hol,aug_hol]
  simp

def post (c : Bool) (x : Loop × Loop) (ε : Loop) :=
  if c then (x.1, x.2.trans ε) else (x.1.trans ε, x.2)

def bar (c : Bool) (z : ℂ) := if c then conj z else z

lemma post_diff (c : Bool) (x : Loop × Loop) (ε : Loop) (b d : Bool) :
    sample A h m (post c x ε) (.inl (b,d)) - sample A h m x (.inl (b,d)) =
      if d = c then bar c ((hol L ε - 1 : Book L) [b]) else 0 := by
  cases c <;> cases d <;>
    simp [sample,post, Model.samplePoint,Model.point,atLog,bar,single_diff]
  rw [← map_sub,single_diff]
  simp

lemma move_log [FreeLine] (b c : Bool) :
    CanMove (rank m) (sample A h m) (.inl (b,c)) := by
  obtain ⟨ε,e⟩ := around h b
  refine ⟨bar c tatePeriod, by cases c <;> simp [bar,tatePeriod_ne_zero], fun x =>
    ⟨post c x ε, ?_, ?_⟩⟩
  · rw [add_comm,← sub_eq_iff_eq_add,post_diff,e,ite_eq_left rfl,ite_eq_left rfl]
  · rintro (⟨a,d⟩|k) ne le
    · rw [← sub_eq_zero,post_diff,e]
      by_cases hd : d=c
      · subst d
        have : a ≠ b := by rintro rfl; contradiction
        cases c <;> simp [this,bar]
      rw [ite_eq_right hd]
    · simp [rank] at le

lemma move_high [FreeLine] (hm : m+1 ≤ L) (k : Fin m) :
    CanMove (rank m) (sample A h m) (.inr k) := by
  have hk : k.val + 2 ≤ L := by omega
  obtain ⟨ε,g,ne⟩ := nested (k.val+1) hk
  refine ⟨_,ne,fun x => ⟨post false x ε, ?_,?_⟩⟩
  · rw [add_comm,← sub_eq_iff_eq_add]
    exact translation A hk le_rfl x.1 x.2 ε g
  · rintro (⟨a,d⟩|j) nj le
    · rw [← sub_eq_zero,post_diff,g _ (by simp),bar]
      simp
    · change j.val+2 ≤ k.val+2 at le
      have lt : j.val+2 < k.val+2 := le.lt_of_ne (fun e => nj (by congr 1; ext; omega))
      rw [← sub_eq_zero]
      exact (translation A (le.trans hk) le x.1 x.2 ε g).trans (g _ (by rw [tail_length]; exact lt))

lemma move [FreeLine] (hm : m+1 ≤ L) : ∀ i, CanMove (rank m) (sample A h m) i
  | .inl (b,c) => move_log A h m b c
  | .inr k => move_high A h m hm k

end Mono

open Mono

theorem Independence.assemblyStep [FreeLine] : Independence := by
  intro L A
  refine ⟨(model A).continuous,?_⟩
  intro m hm p hp
  have h : 1 ≤ L := by omega
  exact triangular (rank m) (Mono.sample A h m) (.refl base, .refl base) (move A h m hm) p
    (fun x => (model A).vanish h m hm p hp x.1 x.2)

end OAI.NumberTheory.Transcendence.MixedTate.PathSpan
