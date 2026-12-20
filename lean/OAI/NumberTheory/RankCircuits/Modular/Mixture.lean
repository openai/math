module

public import OAI.NumberTheory.RankCircuits.Modular.Binary
public import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z : Type} {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
  {t t' : X → ℚ} {u : Y → ℚ} {v : Z → ℚ} {b k r b' k' r' : ℕ}

namespace Pure

lemma mono (h : Pure k L t) (hk : k ≤ k') : Pure k' L t := by
  obtain ⟨f,loc,sm,e⟩ := h
  exact ⟨f, loc, fun s x => (sm s x).mono hk, e⟩

lemma pull {a : Y → X} (h : Pure k L t) (ha : M.Local L a) :
    Pure k M (fun y => t (a y)) := by
  obtain ⟨f,loc,sm,e⟩ := h
  exact ⟨fun s y => f s (a y), fun s => (loc s).pull ha,
    fun s _ => sm s _, fun _ => e _⟩

lemma mix (h : Pure k L t) : Mixture k 0 L t :=
  ⟨Unit, inferInstance, fun _ => t, by simp, fun _ => h, by simp⟩

variable [Fintype S]

lemma iff : Pure k L t ↔
    ∃ f : S → X → ℚ, (∀ s, L.At s (f s)) ∧ (∀ s x, Small k (f s x)) ∧
      ∀ x, t x = ∏ s, f s x := by
  simp only [Pure, finprod_eq_prod_of_fintype]

lemma const [Nonempty S] (L : Layout S X) {a : ℚ} (h : Small k a) :
    Pure k L (fun _ => a) := by
  classical
  let s := Classical.arbitrary S
  refine iff.mpr ⟨fun j _ => if s = j then a else 1, fun _ _ _ _ => rfl,
    fun j _ => ?_, fun x => (Fintype.prod_ite_eq s (fun _ => a)).symm⟩
  dsimp only
  split
  · exact h
  · exact Small.one

lemma eq [DecidableEq Y] {a a' : X → Y} (ha : L.Local M a) (ha' : L.Local M a') :
    Pure 0 L (fun x => if a x = a' x then 1 else 0) := by
  classical
  refine iff.mpr ⟨fun s x => if M.rel s (a x) (a' x) then 1 else 0, ?_, ?_, ?_⟩
  · intro s x y he
    exact if_congr
      ⟨fun h => M.trans (M.symm (ha s he)) (M.trans h (ha' s he)),
       fun h => M.trans (ha s he) (M.trans h (M.symm (ha' s he)))⟩ rfl rfl
  · intro s x
    dsimp only
    split
    · exact Small.one
    · exact Small.zero
  · intro x
    have h : a x = a' x ↔ ∀ s, M.rel s (a x) (a' x) :=
      ⟨fun e s => by rw [e], fun e => M.separate e⟩
    simp only [Finset.prod_boole, Finset.mem_univ, forall_true_left, h]

lemma entry (h : Pure k L t) (x : X) : Small (k * Fintype.card S) (t x) := by
  obtain ⟨f,_,sm,e⟩ := iff.mp h
  rw [e, ← Finset.card_univ]
  exact Small.prod (fun s _ => sm s x)

lemma mul (h : Pure k L t) (h' : Pure k' L t') :
    Pure (k+k') L (fun x => t x * t' x) := by
  obtain ⟨f,loc,sm,e⟩ := iff.mp h
  obtain ⟨g,loc',sm',e'⟩ := iff.mp h'
  exact iff.mpr ⟨fun s x => f s x * g s x,
    fun s x y h => congrArg₂ _ (loc s x y h) (loc' s x y h),
    fun s x => (sm s x).mul (sm' s x),
    fun x => by rw [e, e', Finset.prod_mul_distrib]⟩

lemma pow (h : Pure k L t) (n : ℕ) : Pure (k*n) (L.pow n) (tpow t n) := by
  obtain ⟨f,loc,sm,e⟩ := iff.mp h
  exact iff.mpr ⟨fun s => tpow (f s) n,
    fun s _ _ h => Finset.prod_congr rfl (fun i _ => loc s _ _ (h i)),
    fun s => Small.pow_entries (sm s),
    fun x => by simp only [tpow_apply, e]; rw [Finset.prod_comm]⟩

lemma map [Fintype S'] (h : Pure k L t) (a : S → S') :
    Pure (k * Fintype.card S) (L.map a) t := by
  classical
  obtain ⟨f,loc,sm,e⟩ := iff.mp h
  refine iff.mpr ⟨fun j x => ∏ s : {s // a s = j}, f s x,
    fun j x y h => Finset.prod_congr rfl (fun s _ => loc s x y (h s s.property)),
    fun j x => ?_, fun x => (e x).trans (Fintype.prod_fiberwise a (fun s => f s x)).symm⟩
  dsimp only
  refine Small.mono (Small.prod (k := k) ?_) (Nat.mul_le_mul_left k ?_)
  · exact fun s _ => sm s x
  rw [Finset.card_univ]
  exact Fintype.card_subtype_le _

lemma contract [Nonempty S] [Fintype Y] {z : X × Y → ℚ}
    (h : Pure k (L.prod M) z) (hc : Fintype.card Y ≤ 2 ^ b) :
    Pure (k+b) L (fun x => ∑ y, z (x,y)) := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · simpa using const (k := k+b) L Small.zero
  obtain ⟨f,loc,sm,e⟩ := iff.mp h
  let (s : S) := Fintype.ofFinite (M.Leg s)
  refine iff.mpr ⟨fun s x => ∑ᶠ y : M.Leg s, f s (x,y.out),
    fun s _ _ h => finsum_congr (fun y => loc s _ _ ⟨h,M.refl ..⟩), ?_, ?_⟩
  · intro s x
    dsimp only
    rw [finsum_eq_sum_of_fintype]
    refine Small.sum (fun _ _ => sm _ _) ?_
    rw [Finset.card_univ]
    exact (Fintype.card_le_of_surjective (M.coord s)
      (fun y => ⟨_,M.coord_out s y⟩)).trans hc
  · intro x
    simp only [e]
    exact M.sum_factor _ (by simp) (fun s y => f s (x,y))
      fun s _ _ h => loc s _ _ ⟨L.refl ..,h⟩

end Pure

namespace Mixture

lemma mono (h : Mixture k r L t) (hk : k ≤ k') (hr : r ≤ r') : Mixture k' r' L t := by
  obtain ⟨I,_,z,c,p,e⟩ := h
  exact ⟨I, inferInstance, z, c.trans (pow_le_pow_right₀ one_le_two hr),
    fun i => (p i).mono hk, e⟩

lemma pull {a : Y → X} (h : Mixture k r L t) (ha : M.Local L a) :
    Mixture k r M (fun y => t (a y)) := by
  obtain ⟨I,_,z,c,p,e⟩ := h
  exact ⟨I, inferInstance, _, c, fun i => (p i).pull ha, fun _ => e _⟩

variable [Fintype S]

lemma entry (h : Mixture k r L t) (x : X) :
    Small (k * Fintype.card S + r) (t x) := by
  obtain ⟨I,_,z,c,p,e⟩ := h
  rw [e]
  exact Small.sum (fun i _ => (p i).entry x) (by simpa)

lemma mul (h : Mixture k r L t) (h' : Mixture k' r' L t') :
    Mixture (k+k') (r+r') L (fun x => t x * t' x) := by
  obtain ⟨I,_,z,c,p,e⟩ := h
  obtain ⟨J,_,z',c',p',e'⟩ := h'
  refine ⟨I × J, inferInstance, _, ?_, fun a => (p a.1).mul (p' a.2), ?_⟩
  · rw [Fintype.card_prod, pow_add]
    exact Nat.mul_le_mul c c'
  · intro x
    dsimp only
    rw [e, e', Finset.sum_mul]
    simp only [Finset.mul_sum, Fintype.sum_prod_type]

lemma map [Fintype S'] (h : Mixture k r L t) (a : S → S') :
    Mixture (k * Fintype.card S) r (L.map a) t := by
  obtain ⟨I,_,z,c,p,e⟩ := h
  exact ⟨I, inferInstance, z, c, fun i => (p i).map a, e⟩

variable [Nonempty S]

lemma contract [Fintype Y] {f : X × Y → ℚ} (h : Mixture k r (L.prod M) f)
    (hc : Fintype.card Y ≤ 2 ^ b) :
    Mixture (k+b) r L (fun x => ∑ y, f (x,y)) := by
  obtain ⟨I,_,z,c,p,e⟩ := h
  refine ⟨I, inferInstance, _, c, fun i => (p i).contract hc, fun x => ?_⟩
  simp only [e]
  exact Finset.sum_comm

lemma padded (h : Mixture k r L t) :
    ∃ z : Fin (2 ^ r) → X → ℚ, (∀ i, Pure k L (z i)) ∧ ∀ x, t x = ∑ i, z i x := by
  obtain ⟨I,_,z,c,p,e⟩ := h
  obtain ⟨a⟩ : Nonempty (I ↪ Fin (2 ^ r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  refine ⟨Function.extend a z (fun _ _ => 0), fun i => ?_, ?_⟩
  · by_cases hi : ∃ j, a j = i
    · obtain ⟨j,rfl⟩ := hi
      rw [a.injective.extend_apply]
      exact p j
    · rw [Function.extend_apply' _ _ _ hi]
      exact Pure.const L Small.zero
  · intro x
    apply (e x).trans
    refine Fintype.sum_of_injective a a.injective _ _ ?_ ?_
    · intro i hi
      rw [Function.extend_apply' _ _ _ hi]
    · intro i
      rw [a.injective.extend_apply]

end Mixture
end OAI.NumberTheory.RankCircuits.Modular
