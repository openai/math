module

public import OAI.NumberTheory.Transcendence.Shared.LogCard
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.SnakeLemma
import Mathlib.Tactic.LinearCombination

/-!
# Counting in finite groups

Size calculus for PoitouTate. Natural log cardinality.
-/

@[expose] public noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate

lemma lc_bij {A B : Type*} {f : A → B} (hf : Bijective f) :
    logCard A = logCard B :=
  logCard_congr (Equiv.ofBijective _ hf)

section
variable {A B C : Type*}

lemma lc_inj [Finite B] [Nonempty A] {f : A → B} (hf : Injective f)
    (h : logCard B ≤ logCard A) : Surjective f := by
  have := Finite.of_injective f hf
  have : Nonempty B := Nonempty.map f inferInstance
  have he := congrArg Real.exp ((logCard_le_of_injective hf).antisymm h)
  rw [exp_logCard, exp_logCard, Nat.cast_inj] at he
  exact ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf, he⟩).2

lemma lc_surj [Finite A] {f : A → B} (hf : Surjective f)
    (h : logCard A ≤ logCard B) : Injective f := by
  cases isEmpty_or_nonempty A with
  | inl _ => exact injective_of_subsingleton _
  | inr _ =>
    obtain ⟨g,hg⟩ := hf.hasRightInverse
    have : Nonempty B := Nonempty.map f inferInstance
    suffices LeftInverse g f from this.injective
    intro x
    obtain ⟨y, rfl⟩ := lc_inj hg.injective h x
    rw [hg y]

lemma lc_subsingleton [Subsingleton A] : logCard A = 0 := by
  cases isEmpty_or_nonempty A <;> simp [logCard, Nat.card_unique]

lemma lc_zero [Finite A] (h : logCard A ≤ 0) : Subsingleton A :=
  (subsingleton_or_nontrivial A).resolve_right fun _ =>
    (logCard_pos A).not_ge h

def lr (f : A → B) := logCard (Set.range f)

lemma lr_inj {f : A → B} (h : Injective f) : lr f = logCard A :=
  logCard_congr (Equiv.ofInjective f h).symm

lemma lr_surj {f : A → B} (h : Surjective f) : lr f = logCard B :=
  lc_bij (f := Subtype.val) ⟨Subtype.val_injective, fun y => ⟨⟨y,h y⟩, rfl⟩⟩

lemma lr_le_source [Finite A] (f : A → B) : lr f ≤ logCard A :=
  logCard_le_of_surjective Set.rangeFactorization_surjective

lemma lr_le_target [Finite B] (f : A → B) : lr f ≤ logCard B :=
  logCard_le_of_injective Subtype.val_injective

lemma inj_of_lr [Finite A] {f : A → B} (h : logCard A ≤ lr f) : Injective f :=
  Subtype.val_injective.comp (lc_surj Set.rangeFactorization_surjective h)

lemma surj_of_lr [Finite B] [Nonempty A] {f : A → B} (h : logCard B ≤ lr f) :
    Surjective f :=
  (lc_inj Subtype.val_injective h).comp Set.rangeFactorization_surjective

variable [AddGroup B] [AddGroup C]
variable {G : Type*} [FunLike G B C] [AddMonoidHomClass G B C]

def exactEquiv {f : A → B} {g : G} (hex : Exact f g) :
    B ≃ Set.range f × Set.range g :=
  let p : B →+ C := g
  (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := p.ker)).trans <|
    (Equiv.prodComm ..).trans <| Equiv.prodCongr
      (Equiv.subtypeEquiv (Equiv.refl B) hex)
      (QuotientAddGroup.quotientKerEquivRange p).toEquiv

lemma fin_exact [Finite A] [Finite C] {f : A → B} {g : G} (hex : Exact f g) : Finite B :=
  Finite.of_equiv _ (exactEquiv hex).symm

lemma lc_exact [Finite B] {f : A → B} {g : G} (hex : Exact f g) :
    logCard B = lr f + lr g := by
  have : Nonempty (Set.range f) := ⟨⟨0,(hex _).mp (map_zero g)⟩⟩
  rw [logCard_congr (exactEquiv hex), logCard_prod]
  rfl

lemma lc_short [Finite B] {f : A → B} {g : G}
    (hi : Injective f) (hex : Exact f g) (hs : Surjective g) :
    logCard B = logCard A + logCard C := by
  rw [lc_exact hex, lr_inj hi, lr_surj hs]

lemma lc_subgroup [Finite A] [AddGroup A] (H : AddSubgroup A) :
    logCard A = logCard (A ⧸ H) + logCard H :=
  (logCard_congr AddSubgroup.addGroupEquivQuotientProdAddSubgroup).trans (logCard_prod ..)

end

/-! ## Snake lemma sequences (six-term, injective left end) -/

variable {K₁ K₂ K₃ C₁ C₂ C₃ : Type*} [AddCommGroup K₁] [AddCommGroup K₂] [AddCommGroup K₃]
    [AddCommGroup C₁] [AddCommGroup C₂] [AddCommGroup C₃]

structure Six (i : K₁ →+ K₂) (j : K₂ →+ K₃) (p : C₁ →+ C₂) (q : C₂ →+ C₃) where
  δ : K₃ →+ C₁
  inj : Injective i
  k : Exact i j
  left : Exact j δ
  right : Exact δ p
  c : Exact p q

namespace Six

variable {i : K₁ →+ K₂} {j : K₂ →+ K₃} {p : C₁ →+ C₂} {q : C₂ →+ C₃}
  (h : Six i j p q)

include h

variable [Finite K₂] [Finite K₃] [Finite C₁] [Finite C₂]

lemma euler :
    logCard C₂ - logCard K₂ =
      (logCard C₁ - logCard K₁) + (lr q - logCard K₃) := by
  linear_combination
    lc_exact h.c - lc_exact h.k - lr_inj h.inj + lc_exact h.left - lc_exact h.right

variable [Finite C₃]

lemma euler_le :
    logCard C₂ - logCard K₂ ≤
      (logCard C₁ - logCard K₁) + (logCard C₃ - logCard K₃) := by
  rw [h.euler]
  exact add_le_add le_rfl (sub_le_sub_right (lr_le_target _) _)

lemma surj
    (he : (logCard C₁ - logCard K₁) + (logCard C₃ - logCard K₃) ≤
      logCard C₂ - logCard K₂) :
    Surjective q := by
  apply surj_of_lr
  linear_combination he + h.euler
end Six

/-- Exact row with zeros at both ends. -/
structure Row (K M N C : Type*) [AddCommGroup K] [AddCommGroup M] [AddCommGroup N] [AddCommGroup C] where
  i : K →+ M
  d : M →+ N
  p : N →+ C
  inj : Injective i
  left : Exact i d
  right : Exact d p
  surj : Surjective p

namespace Row

variable {M₁ M₂ M₃ N₁ N₂ N₃ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃]

structure Map (x : Row K₁ M₁ N₁ C₁) (y : Row K₂ M₂ N₂ C₂) where
  k : K₁ →+ K₂
  m : M₁ →+ M₂
  n : N₁ →+ N₂
  c : C₁ →+ C₂
  i : ∀ a, m (x.i a) = y.i (k a)
  d : ∀ a, n (x.d a) = y.d (m a)
  p : ∀ a, c (x.p a) = y.p (n a)

variable {x : Row K₁ M₁ N₁ C₁} {y : Row K₂ M₂ N₂ C₂} {z : Row K₃ M₃ N₃ C₃}

structure Snake (f : Map x y) (g : Map y z) : Prop where
  mi : Injective f.m
  me : Exact f.m g.m
  ms : Surjective g.m
  ni : Injective f.n
  ne : Exact f.n g.n

namespace Snake
variable {f : Map x y} {g : Map y z} (h : Snake f g)
include h

lemma ki : Injective f.k := fun a b e =>
  x.inj (h.mi (by rw [f.i, f.i, e]))

lemma ke : Exact f.k g.k := by
  intro b
  rw [← z.inj.eq_iff, map_zero, ← g.i, h.me]
  constructor
  · rintro ⟨a, ea⟩
    obtain ⟨t, rfl⟩ := (x.left a).mp <| h.ni (by
      rw [f.d, ea, y.left.apply_apply_eq_zero, map_zero])
    exact ⟨t, y.inj (by rw [← f.i, ea])⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, f.i t⟩

lemma ce : Exact f.c g.c := by
  intro b
  obtain ⟨v,rfl⟩ := y.surj b
  rw [g.p, z.right]
  constructor
  · rintro ⟨w, ew⟩
    obtain ⟨u,rfl⟩ := h.ms w
    obtain ⟨t, et⟩ := (h.ne (v - y.d u)).mp (by rw [map_sub, g.d, ew, sub_self])
    exact ⟨x.p t, by rw [f.p, et, map_sub, y.right.apply_apply_eq_zero, sub_zero]⟩
  · rintro ⟨a, ea⟩
    apply (z.right _).mp
    rw [← g.p, ← ea]
    obtain ⟨t,rfl⟩ := x.surj a
    rw [f.p, g.p, h.ne.apply_apply_eq_zero, map_zero]

local notation "I(" t ")" => AddMonoidHom.toIntLinearMap t

def six : Six f.k g.k f.c g.c where
  δ := (SnakeLemma.δ' I(x.d) I(y.d) I(z.d) I(f.m) I(g.m) h.me
      I(f.n) I(g.n) h.ne (LinearMap.ext f.d) (LinearMap.ext g.d)
      I(z.i) z.left I(x.p) x.right h.ms h.ni).toAddMonoidHom
  inj := h.ki
  k := h.ke
  left := SnakeLemma.exact_δ'_right I(x.d) I(y.d) I(z.d) I(f.m) I(g.m) h.me
      I(f.n) I(g.n) h.ne (LinearMap.ext f.d) (LinearMap.ext g.d)
      I(y.i) y.left I(z.i) z.left I(x.p) x.right
      h.ms h.ni I(g.k) (LinearMap.ext g.i) z.inj
  right := SnakeLemma.exact_δ'_left I(x.d) I(y.d) I(z.d) I(f.m) I(g.m) h.me
      I(f.n) I(g.n) h.ne (LinearMap.ext f.d) (LinearMap.ext g.d)
      I(z.i) z.left I(x.p) x.right I(y.p) y.right
      h.ms h.ni I(f.c) (LinearMap.ext f.p) x.surj
  c := h.ce

lemma six_eq (a : K₃) (b : M₂) (hb : g.m b = z.i a) (c : N₁) (hc : f.n c = y.d b) :
    h.six.δ a = x.p c :=
  SnakeLemma.δ'_eq I(x.d) I(y.d) I(z.d) I(f.m) I(g.m) h.me
      I(f.n) I(g.n) h.ne (LinearMap.ext f.d) (LinearMap.ext g.d)
      I(z.i) z.left I(x.p) x.right h.ms h.ni a b hb c hc

end Snake
end Row

end OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate
