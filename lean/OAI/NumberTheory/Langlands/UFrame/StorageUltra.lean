module

public import OAI.NumberTheory.Langlands.StorageBasic
public import OAI.NumberTheory.Langlands.UFrame.Order
public import OAI.NumberTheory.Langlands.UFrame.Ring
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Ultraproduct stores
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.UFrame

open Filter

variable {I : Type*} (U : UFrame I)

section

variable {X : I → Type*}

instance [∀ i, Compl (X i)] : Compl (U.Germ X) := ⟨U.map fun _ => (·ᶜ)⟩
instance [∀ i, SDiff (X i)] : SDiff (U.Germ X) := ⟨U.map₂ fun _ => (· \ ·)⟩
instance [∀ i, HImp (X i)] : HImp (U.Germ X) := ⟨U.map₂ fun _ => (· ⇨ ·)⟩

@[ultra_rule]
theorem cls_compl [∀ i, Compl (X i)] (x : ∀ i, X i) :
    (U.cls x)ᶜ = U.cls (fun i => (x i)ᶜ) := rfl

@[ultra_rule]
theorem cls_sdiff [∀ i, SDiff (X i)] (x y : ∀ i, X i) :
    U.cls x \ U.cls y = U.cls (fun i => x i \ y i) := rfl

@[ultra_rule]
theorem cls_himp [∀ i, HImp (X i)] (x y : ∀ i, X i) :
    (U.cls x ⇨ U.cls y) = U.cls (fun i => x i ⇨ y i) := rfl

@[ultra_rule]
theorem cls_disjoint [∀ i, SemilatticeInf (X i)] [∀ i, OrderBot (X i)] (x y : ∀ i, X i) :
    Disjoint (U.cls x) (U.cls y) ↔ ∀ᶠ i in U.f, Disjoint (x i) (y i) := by
  simp only [disjoint_iff]
  exact U.cls_eq

instance [∀ i, BooleanAlgebra (X i)] : BooleanAlgebra (U.Germ X) where
  toDistribLattice := inferInstance
  toCompl := inferInstance
  sdiff := (· \ ·)
  himp := (· ⇨ ·)
  toTop := inferInstance
  toBot := inferInstance
  inf_compl_le_bot := by ultra with i; exact BooleanAlgebra.inf_compl_le_bot
  top_le_sup_compl := by ultra with i; exact BooleanAlgebra.top_le_sup_compl
  le_top _ := le_top
  bot_le _ := bot_le
  sdiff_eq := by ultra with i; exact BooleanAlgebra.sdiff_eq
  himp_eq := by ultra with i; exact BooleanAlgebra.himp_eq

end

variable (S : I → Store)

abbrev store : Store where
  Region := U.Germ (fun i => (S i).Region)
  Move := U.Germ (fun i => (S i).Move)
  act := U.map₂ fun i => (S i).act
  Tiny := U.Pred fun i => (S i).Tiny
  act_bot := by ultra with i; exact (S i).act_bot
  act_sup := by ultra with i; exact (S i).act_sup
  act_inf := by ultra with i; exact (S i).act_inf
  one_act := by ultra with i; exact (S i).one_act
  mul_act := by ultra with i; exact (S i).mul_act
  tiny_bot := by ultra with i; exact (S i).tiny_bot
  tiny_mono := by ultra with i; exact @Store.tiny_mono (S i)
  tiny_sup := by ultra with i; exact @Store.tiny_sup (S i)
  tiny_act := by ultra with i; exact (S i).tiny_act
  split := by ultra with i; exact (S i).split
  fresh := by ultra with i; exact (S i).fresh
  glue' := by ultra with i; exact @Store.glue' (S i)
  extend' := by ultra with i; exact (S i).extend'
  act_injective := by
    unfold Function.Injective
    ultra with i; exact (S i).act_injective
  move_ext := by
    simp only [funext_iff]
    ultra with i
    exact fun _ _ h => (S i).move_ext (funext h)

@[ultra_rule] theorem store_act (m r) :
    (U.store S).act (U.cls m) (U.cls r) = U.cls (fun i => (S i).act (m i) (r i)) := rfl

@[ultra_rule] theorem store_tiny (r) :
    (U.store S).Tiny (U.cls r) ↔ ∀ᶠ i in U.f, (S i).Tiny (r i) := Iff.rfl

@[ultra_rule] theorem store_agree (r m n) :
    (U.store S).Agree (U.cls r) (U.cls m) (U.cls n) ↔
      ∀ᶠ i in U.f, (S i).Agree (r i) (m i) (n i) := by
  unfold Store.Agree
  constructor <;> intro h
  · ultra at h; exact h
  · ultra; exact h

@[ultra_rule] theorem store_bank (r) :
    (U.store S).Bank (U.cls r) ↔ ∀ᶠ i in U.f, (S i).Bank (r i) := by
  unfold Store.Bank
  constructor <;> intro h
  · ultra at h; exact h
  · ultra; exact h

theorem store_tiny_lift {r} (hr : (U.store S).Tiny r) :
    ∃ s, U.cls s = r ∧ ∀ i, (S i).Tiny (s i) := by
  classical
  obtain ⟨r, rfl⟩ := U.cls_surjective r
  refine ⟨fun i => if (S i).Tiny (r i) then r i else ⊥,
    U.cls_eq.mpr (((U.store_tiny S _).mp hr).mono fun _ h => ite_eq_left h), fun i => ?_⟩
  dsimp only
  split
  · assumption
  · exact (S i).tiny_bot

instance [U.CI] : DirectedStore (U.store S) where
  directed r hr := by
    obtain ⟨d, hd⟩ := CI.exists_tendsto U
    choose s he hs using fun n => U.store_tiny_lift S (hr n)
    have aux (i : I) (n : ℕ) : ∃ t, (S i).Tiny t ∧ ∀ k < n, s k i ≤ t := by
      induction n with
      | zero => exact ⟨_, (S i).tiny_bot, by simp⟩
      | succ n ih =>
        obtain ⟨t, ht, h⟩ := ih
        refine ⟨_, ht.sup (hs n i), fun k hk => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkn | rfl
        · exact le_trans (h _ hkn) le_sup_left
        · exact le_sup_right
    choose t ht h using fun i => aux i (d i)
    refine ⟨U.cls t, (U.store_tiny S _).mpr (Eventually.of_forall ht), fun n => ?_⟩
    rw [← he]
    ultra
    exact (hd.eventually (eventually_gt_atTop n)).mono fun i hi => h i n hi

theorem directed_store [∀ i, DirectedStore (S i)] : DirectedStore (U.store S) where
  directed r hr := by
    choose s he hs using fun n => U.store_tiny_lift S (hr n)
    choose t ht h using fun i => DirectedStore.directed (fun n => s n i) (fun n => hs n i)
    refine ⟨U.cls t, (U.store_tiny S _).mpr (Eventually.of_forall ht), fun n => ?_⟩
    rw [← he]
    ultra with i; exact h i n

end OAI.NumberTheory.Langlands.UFrame
