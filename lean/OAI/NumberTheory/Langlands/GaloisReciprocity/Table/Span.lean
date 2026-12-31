module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Transverse shifts of finite modules

Elementary cardinal estimates used to bound the eventual table's row module.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

variable (R : Type) [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

def size (B : Set M) : ℕ := Nat.card (Submodule.span R B)

/-- The direction `t` generates a free line disjoint from the span. -/
def Spare (B : Set M) (t : M) : Prop := ∀ c : R, c • t ∈ Submodule.span R B → c = 0

variable {R} {B C : Set M} {t : M}

lemma Spare.same (h : Spare R B t) {x : M} {c d : R}
    (hc : x + c • t ∈ Submodule.span R B) (hd : x + d • t ∈ Submodule.span R B) :
    c = d := by
  apply sub_eq_zero.mp
  apply h
  rw [sub_smul, ← add_sub_add_left_eq_sub _ _ x]
  exact (Submodule.span R B).sub_mem hc hd

variable [Finite M]

lemma Spare.shift (h : Spare R B t) (cover : ∀ a ∈ B, ∃ d : R, a + d • t ∈ C)
    (small : size R C ≤ size R B) : Spare R C t := by
  let S := Submodule.span R B
  let T := Submodule.span R C
  have lift (x : M) (hx : x ∈ Submodule.span R B) : ∃ d : R, x + d • t ∈ T := by
    induction hx using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨d, hd⟩ := cover a ha
      exact ⟨d, Submodule.subset_span hd⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ ix iy =>
      obtain ⟨c, hc⟩ := ix
      obtain ⟨d, hd⟩ := iy
      exact ⟨c + d, by rw [add_smul, add_add_add_comm]; exact T.add_mem hc hd⟩
    | smul a x _ ix =>
      obtain ⟨d, hd⟩ := ix
      exact ⟨a * d, by rw [mul_smul, ← smul_add]; exact T.smul_mem a hd⟩
  choose d hd using fun x : S => lift x.1 x.2
  let f (x : S) : T := ⟨_, hd x⟩
  have sep (x y : S) (c : R) (e : (f x).1 = (f y).1 + c • t) : x = y ∧ c = 0 := by
    change x.1 + _ = y.1 + d y • t + _ at e
    rw [add_assoc, ← add_smul] at e
    have e' : x.1 - y.1 = (d y + c - d x) • t := by
      rwa [sub_smul, sub_eq_sub_iff_add_eq_add, add_comm _ y.1]
    have ez : d y + c - d x = 0 := h _ (e' ▸ S.sub_mem x.2 y.2)
    rw [ez, zero_smul, sub_eq_zero] at e'
    have := Subtype.ext e'
    subst y
    exact ⟨rfl, by simpa using sub_eq_zero.mp ez⟩
  have inj : Function.Injective f := fun x y e => (sep x y 0 (by simp [e])).1
  intro c hc
  obtain ⟨x, hx⟩ := (inj.bijective_of_nat_card_le small).2
    ⟨_, T.add_mem (f 0).2 hc⟩
  exact (sep x 0 c (congrArg Subtype.val hx)).2

lemma Spare.table (h : Spare R B t) (k : B → B → R)
    (small : ∀ b, size R (Set.range fun a : B => a.1 + k a b • t) ≤ size R B) :
    size R (Set.range k) ≤ size R B := by
  let C (b : B) := Set.range fun a : B => a.1 + k a b • t
  have hC (b) : Spare R (C b) t :=
    h.shift (fun a ha => ⟨_, ⟨⟨a, ha⟩, rfl⟩⟩) (small b)
  -- Each element of the row span has a witness in the original module.
  let S := Submodule.span R B
  let T (b) := Submodule.span R (C b)
  have lift (v) (hv : v ∈ Submodule.span R (Set.range k)) :
      ∃ x : S, ∀ b, x.1 + v b • t ∈ T b := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a, rfl⟩ := hv
      exact ⟨⟨_, Submodule.subset_span a.2⟩, fun _ => Submodule.subset_span ⟨a, rfl⟩⟩
    | zero => exact ⟨0, by simp⟩
    | add v w _ _ iv iw =>
      obtain ⟨x, hx⟩ := iv
      obtain ⟨y, hy⟩ := iw
      refine ⟨x + y, fun b => ?_⟩
      change x.1 + y.1 + (v b + w b) • t ∈ _
      rw [add_smul, add_add_add_comm]
      exact (T b).add_mem (hx b) (hy b)
    | smul a v _ iv =>
      obtain ⟨x, hx⟩ := iv
      refine ⟨a • x, fun b => ?_⟩
      change a • x.1 + (a * v b) • t ∈ _
      rw [mul_smul, ← smul_add]
      exact (T b).smul_mem a (hx b)
  choose x hx using fun v : Submodule.span R (Set.range k) => lift v.1 v.2
  refine Nat.card_le_card_of_injective x (fun v w e => Subtype.ext (funext fun b => ?_))
  exact (hC b).same (e ▸ hx v b) (hx w b)

lemma exists_spare_pi {ι : Type} [Finite ι] [Finite R] (B : Set (ι → R))
    (h : size R B < Nat.card ι) : ∃ t, Spare R B t := by
  classical
  by_contra! hn
  unfold Spare at hn
  push Not at hn
  choose c hc hc' using fun i : ι => hn (Pi.single i 1)
  let f (i : ι) : Submodule.span R B := ⟨_, hc i⟩
  refine h.not_ge (Nat.card_le_card_of_injective f ?_)
  intro i j e
  by_contra hij
  have he : (c i • Pi.single i (1 : R)) i = (c j • Pi.single j (1 : R)) i :=
    congrArg (fun v => v.1 i) e
  exact hc' i (by simpa [hij] using he)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
