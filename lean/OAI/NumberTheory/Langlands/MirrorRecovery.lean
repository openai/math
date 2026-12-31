module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Fourier
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tape.Weave

/-! Recovering fine deck periodicity from coarse deck periodicity. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


open Fourier

variable {ι : Type} [Fintype ι] [Phases]

section strings
variable {V : Type*} [AddCommGroup V] [Module K0 V]

def obeys (B : Matrix ι ι ℤ) (u : ι → P) (f : (ι → P) → V) :=
  ∀ x {l}, Periods l → f (x+l) = deck B u l x • f x

variable (B : Matrix ι ι ℤ) (u : ι → P)

/-- Translate and retwist. -/
def bend (t : ι → P) (f : (ι → P) → V) (x : ι → P) :=
  (pairing (mp B *ᵥ t) x)⁻¹ • f (x+t)

/-- Deck jump. -/
def jump (l : ι → P) (f : (ι → P) → V) (x : ι → P) :=
  (deck B u l x)⁻¹ • f (x+l)

variable [PhaseLaws] (f : (ι → P) → V)

lemma jump_bend (l t x) :
    jump B u l (bend B t f) x =
    (pairing (mp B *ᵥ t) x)⁻¹ • pairing l (mp B *ᵥ t)^2 • jump B u l f (x+t) := by
  unfold jump bend
  rw [add_right_comm, pairing_add_right,
    show deck B u l (x+t) = deck B u l x * pairing l (mp B *ᵥ t) by
      unfold deck; rw [mulVec_add,add_right_comm, pairing_add_right,mul_assoc]]
  simp only [smul_smul]
  congr 1
  rw [pairing_swap (mp B *ᵥ t) l]
  field_simp [pairing_ne]

lemma jump_jump (hs : B.IsSymm) {l k} (hl : Periods l) (hk : Periods k) :
    jump B u k (jump B u l f) = jump B u (l+k) f := by
  funext x
  unfold jump
  rw [deck_add hs u hl hk, _root_.mul_inv_rev,smul_smul, add_assoc, add_comm k]

lemma obeys_iff : obeys B u f ↔ ∀ l, Periods l → jump B u l f = f := by
  constructor
  · exact fun h l hl => funext fun x => by rw [jump,h x hl, inv_smul_smul₀ (deck_ne _ _ _ _)]
  · intro h x l hl
    conv_rhs => rw [← h l hl]
    rw [jump,smul_inv_smul₀ (deck_ne _ _ _ _)]

lemma jump_eq (hs : B.IsSymm) (l x) :
    jump B u l f x = (deck B u l 0)⁻¹ • bend B l f x := by
  unfold jump bend
  rw [smul_smul, ← mul_inv]
  unfold deck
  rw [mulVec_zero,zero_add,pairing_mp_mulVec, ← mp_transpose,hs.eq,mul_assoc,
    ← pairing_add_right, add_comm u]

variable [DecidableEq ι] (n : ℤ) [NeZero n]

def harvest (x) :=
  ∑ k : Keys ι n, jump B u (n • point k) f x

omit [Fintype ι] [DecidableEq ι] [Phases] [PhaseLaws] [NeZero n] in
lemma _root_.OAI.NumberTheory.Langlands.ED.Code.Periods.mulZ {l : ι → P} (hl : Periods l) :
    Periods (n • l) := fun i => (hl i).zsmul _

lemma harvest_obeys (hs : B.IsSymm)
    (coarse : ∀ l, Periods l → jump B u (n • l) f = f) :
    obeys B u (harvest B u f n) := by
  rw [obeys_iff]
  intro l hl
  obtain ⟨y,rfl⟩ : ∃ y, l = n • y := ⟨fun i => l i / n,
    funext fun _ => by rw [Pi.smul_apply,zsmul_eq_mul,mul_div_cancel₀ _ (by
      exact_mod_cast NeZero.ne n)]⟩
  obtain ⟨e,he⟩ := Fourier.shift hl
  funext x
  rw [jump,harvest,Finset.smul_sum,harvest]
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  change jump B u (n • y) _ x = _
  rw [jump_jump B u f hs (periodic k) hl]
  obtain ⟨m,hm,eq⟩ := redV_eq (show redV (point (e k)) = redV (point k + y) by
    rw [he,map_add,add_comm])
  rw [← smul_add,eq,smul_add,add_comm,← jump_jump B u f hs (hm.mulZ _) (periodic _),
    coarse m hm]

lemma harvest_fixed (h : obeys B u f) x :
    harvest B u f n x = (Fintype.card (Keys ι n) : K0) • f x := by
  simp only [harvest,(obeys_iff ..).mp h _ (periodic _),
    Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]

lemma harvest_zero [Division] [TorsionData] [UnaryLaws]
    (t : Keys ι n → ι → P) (ht : ∀ j, mp B *ᵥ t j = point j)
    (h : ∀ j x, harvest B u (bend B (t j) f) n x = 0) :
    f = 0 := by
  funext x
  suffices jump B u (n • point (0 : Keys ι n)) f x = 0 by
    simpa [point_zero,jump] using this
  refine isolate (fun k => jump B u (n • point k) f x) (fun j => ?_)
  have := h j (x - t j)
  simp only [harvest,jump_bend, ht, sub_add_cancel, ← Finset.smul_sum] at this
  exact (smul_eq_zero_iff_right (inv_ne_zero (pairing_ne _ _))).mp this

end strings


namespace Tape

variable {C : Ac.{0}} [Abel C] [Space C] {X : C}

omit [Phases] in
lemma scale_mem {I : Type} {S : Tape I X} {f} (a : K0) (hf : f ∈ S) : a • f ∈ S := by
  obtain ⟨z,rfl⟩ := hf
  exact ⟨a • z,funext (fun _ => Space.map_smul ..)⟩

/-- Tape with coarse periodicity. -/
structure Coarse (T : Tape (ι → P) X) (B : Matrix ι ι ℤ) (u : ι → P) (n : ℤ) : Prop where
  symm : B.IsSymm
  move {f} : f ∈ T → ∀ t, Periods (n • (mp B *ᵥ t)) → bend B t f ∈ T
  period {f} : f ∈ T → ∀ l, Periods l → jump B u (n • l) f = f

namespace Coarse

variable [PhaseLaws] {T : Tape (ι → P) X} {B : Matrix ι ι ℤ} {u : ι → P}
variable {n : ℤ} [NeZero n] (h : T.Coarse B u n)

include h

omit [NeZero n] in
lemma jump_mem {f} (hf : f ∈ T) {l} (hl : Periods l) : jump B u l f ∈ T := by
  simp_rw [show jump B u l f = (deck B u l 0)⁻¹ • bend B l f from
    funext (jump_eq B u f h.symm l)]
  exact scale_mem _ (h.move hf _ ((hl.mulVec _).mulZ n))

variable [DecidableEq ι]

lemma harvest_mem {f} (hf : f ∈ T) : harvest B u f n ∈ T :=
  sum_values (fun _ _ => h.jump_mem hf (periodic _))

omit h [PhaseLaws] in
lemma harvest_eval {A : C} (f : (ι → P) → Mor A X) (a : El A) (x) :
    harvest B u f n x a = harvest B u (fun y => f y a) n x := by simp [harvest,jump]

lemma recover : ∃ S : Tape (ι → P) X, ∀ f, f ∈ S ↔ f ∈ T ∧ obeys B u f := by
  have : T.has (harvest B u T.val n) := fun y => by
    simp only [harvest_eval]; exact h.harvest_mem (read_mem ..)
  obtain ⟨p,hp⟩ := this.lift
  have eq (y) : T.read (p y) = harvest B u (T.read y) n := funext fun x => by
    rw [read,← Mor.seq_apply,congrFun hp x,harvest_eval]; rfl
  refine ⟨T.cut p.range, fun f => ?_⟩
  rw [mem_cut]
  constructor
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨read_mem .., eq y ▸ harvest_obeys _ _ _ _ h.symm (h.period (read_mem ..))⟩
  · rintro ⟨⟨y,rfl⟩,hf⟩
    refine ⟨y,?_,rfl⟩
    rw [← Space.smul_mem_iff (show (Fintype.card (Keys ι n) : K0) ≠ 0 from by
      exact_mod_cast Fintype.card_pos.ne')]
    exact ⟨y,T.read_injective (funext fun x => by rw [eq,harvest_fixed _ _ _ n hf x,
      read,read,Space.map_smul])⟩

lemma mass [Division] [TorsionData] [UnaryLaws] [Measured C]
    (onto : Function.Surjective (mp B).mulVec)
    (S : Tape (ι → P) X) (hS : ∀ f, f ∈ T → obeys B u f → f ∈ S) :
    T.mass ≤ ((n : ℝ)^2)^(Fintype.card ι) * S.mass := by
  choose t ht using fun j : Keys ι n => onto (point j)
  have ok (j) : S.has (harvest B u (bend B (t j) T.val) n) := by
    intro y
    simp only [harvest_eval,bend,Space.smul_apply]
    have mem := h.move (read_mem T y) (t j) (by rw [ht]; exact periodic j)
    exact hS _ (h.harvest_mem mem) (harvest_obeys _ _ _ _ h.symm (h.period mem))
  choose p hp using fun j => (ok j).lift
  have monic : (bipro.lift p).Monic := by
    intro x y hx
    refine sub_eq_zero.mp (T.read_injective ?_)
    rw [read_zero]
    refine harvest_zero B u _ n t ht (fun j z => ?_)
    have : p j (x-y) = 0 := by
      rw [← bipro.lift_proj p j,Mor.seq_apply]; simp [hx]
    have e := Mor.congr (congrFun (hp j).symm z) (x-y)
    rw [Mor.seq_apply,this,Mor.map_zero,harvest_eval] at e
    simp only [bend,Space.smul_apply] at e; exact e
  have e : (Fintype.card (Keys ι n) : ℝ) = ((n : ℝ)^2)^(Fintype.card ι) := by
    exact_mod_cast Fourier.card
  have := (len C).monic_le monic
  rwa [Length.apply_bipro, Finset.sum_const,Finset.card_univ,nsmul_eq_mul,e] at this

end Coarse
end Tape

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
