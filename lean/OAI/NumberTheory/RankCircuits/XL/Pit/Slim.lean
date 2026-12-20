module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Spark
import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

open Module

variable {m n : ℕ} {X Y : Type}

lemma thin_mono (h : Thin p m X) (le : m ≤ n) : Thin p n X :=
  ⟨h.1,h.2.trans (Nat.pow_le_pow_right p.2.pos le)⟩

lemma thin_module (p : Nat.Primes) (V : Type) [AddCommGroup V] [Module (F p) V] [Finite V] :
    Thin p (finrank (F p) V) V := ⟨inferInstance,(Thin.card_module p _).le⟩

lemma thin_F (p : Nat.Primes) : Thin p 1 (F p) :=
  ⟨inferInstance,by rw [pow_one]; exact Thin.card_p.le⟩

lemma thin_family (p : Nat.Primes) (ι : Type) [Finite ι] :
    Thin p (Nat.card ι) (ι → F p) :=
  ⟨inferInstance,by rw [Nat.card_fun, Thin.card_p]⟩

lemma thin_sub {P Q : X → Prop} (h : Thin p n {x // Q x})
    (hsub : ∀ x, P x → Q x) : Thin p n {x // P x} :=
  h.inj (fun x => ⟨x,hsub _ x.property⟩)
    (fun _ _ e => Subtype.ext (congrArg (fun x : Subtype Q => x.val) e))

lemma thin_prod (hx : Thin p m X) (hy : Thin p n Y) : Thin p (m+n) (X × Y) := by
  have := hx.1
  have := hy.1
  exact ⟨inferInstance,by rw [Nat.card_prod,pow_add]; exact Nat.mul_le_mul hx.2 hy.2⟩

lemma thin_zero (p : Nat.Primes) (X : Type) [Subsingleton X] : Thin p 0 X := by
  refine ⟨inferInstance,?_⟩
  cases nonempty_fintype X
  rw [pow_zero, Nat.card_eq_fintype_card]
  exact Fintype.card_le_one_iff.mpr (fun _ _ => Subsingleton.elim ..)

/-- Mark points satisfying P in at most p^m ways,
with tied points differing in the thinner layer Q. -/
lemma thin_step [AddCommGroup X] {P Q : X → Prop}
    (b : Thin p m Y) (h : Thin p n (Subtype Q)) (f : Subtype P → Y)
    (sep : ∀ x y, f x = f y → Q (x.val - y.val)) :
    Thin p (m+n) (Subtype P) := by
  cases isEmpty_or_nonempty (Subtype P)
  · exact thin_mono (thin_zero ..) (Nat.zero_le _)
  refine (thin_prod b h).inj
    (fun x => (f x,⟨_,sep x (invFun f (f x)) (invFun_eq ⟨x,rfl⟩).symm⟩)) ?_
  intro x y e
  have he : f x = f y := congrArg Prod.fst e
  have ee : x.val - (invFun f (f x)).val = y.val - (invFun f (f y)).val :=
    congrArg (fun z => z.2.val) e
  rw [he] at ee
  exact Subtype.ext (sub_left_inj.mp ee)

lemma fixed_residue {x : kL p} (h : x ^ (p : ℕ) = x) :
    ∃ a : F p, algebraMap (F p) (kL p) a = x :=
  (show (⊥ : Subfield (kL p)) ≤ (algebraMap (F p) (kL p)).fieldRange from bot_le)
    ((Subfield.mem_bot_iff_pow_eq_self _ p).mpr h)

/-- A set of vectors whose linear relations also hold after p-th powering
coefficients has at most p^dim elements. -/
lemma thin_descent {V : Type} [AddCommGroup V] [Module (kL p) V]
    [FiniteDimensional (kL p) V]
    (v : X → V) (inj : Injective v)
    (h : ∀ {ι : Type} [Fintype ι] (a : ι → X) (b : ι → kL p) x,
      ∑ i, b i • v (a i) = v x → ∑ i, (b i ^ (p : ℕ)) • v (a i) = v x) :
    Thin p (finrank (kL p) V) X := by
  obtain ⟨ι,a,-,hs,li⟩ := exists_linearIndependent' (kL p) v
  have := li.finite
  cases nonempty_fintype ι
  have repr (x : X) :
      ∃ c : ι → F p, ∑ i, algebraMap (F p) (kL p) (c i) • (v ∘ a) i = v x := by
    have hmem : v x ∈ Submodule.span (kL p) (Set.range (v ∘ a)) :=
      hs.symm ▸ Submodule.subset_span (Set.mem_range_self x)
    obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem

    have he := Fintype.linearIndependent_iffₛ.mp li (fun i => b i ^ (p : ℕ)) b
      ((h a b x hb).trans hb.symm)
    choose c hc using fun i => fixed_residue (he i)
    exact ⟨c,by simpa only [hc] using hb⟩
  choose c hc using repr
  refine thin_mono ((thin_family p ι).inj c ?_) ?_
  · intro x y e
    apply inj
    rw [← hc x, ← hc y,e]
  · rw [Nat.card_eq_fintype_card]
    exact li.fintype_card_le_finrank

end OAI.NumberTheory.RankCircuits.XL.Pit
