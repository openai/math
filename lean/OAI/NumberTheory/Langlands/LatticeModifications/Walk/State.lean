module

public import OAI.Combinatorics.Langlands.RankFn
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Order.Hom.Bounded
public import Mathlib.Order.Filter.AtTopBot.Group
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-!
# Finite integer states

State space for P4. Levels indexed in increasing-cut
convention. Trace, d₁ and other sums **unnormalized**, even when notation
resembles normalized notation of the paper.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk

open Function
open Filter hiding map_bot map_top map

lemma finite_support {A : Type*} [Zero A] {f : ℤ → A}
    (hb : ∀ᶠ i in atBot, f i = 0) (ht : ∀ᶠ i in atTop, f i = 0) :
    HasFiniteSupport f := by
  obtain ⟨a, ha⟩ := eventually_atBot.mp hb
  obtain ⟨b, hb⟩ := eventually_atTop.mp ht
  apply (Set.finite_Icc a b).subset
  intro i hi
  exact ⟨le_of_not_gt fun h => hi (ha i h.le), le_of_not_gt fun h => hi (hb i h.le)⟩

structure State (L : Type*) [PartialOrder L] [BoundedOrder L] where
  toFun : ℤ → L
  mono' : Monotone toFun
  eventually_bot' : ∀ᶠ i in atBot, toFun i = ⊥
  eventually_top' : ∀ᶠ i in atTop, toFun i = ⊤

namespace State

open Combinatorics.Langlands

section
variable {L M : Type*} [PartialOrder L] [BoundedOrder L]
  [PartialOrder M] [BoundedOrder M] (F G : State L)

instance : FunLike (State L) ℤ L where
  coe := toFun
  coe_injective := by rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ rfl; rfl

@[ext] lemma ext (h : ∀ i, F i = G i) : F = G := DFunLike.ext F G h

@[simp] lemma mk_apply (f : ℤ → L) (hf hb ht) (i : ℤ) : mk f hf hb ht i = f i := rfl

lemma mono : Monotone F := F.mono'
lemma eventually_bot : ∀ᶠ i in atBot, F i = ⊥ := F.eventually_bot'
lemma eventually_top : ∀ᶠ i in atTop, F i = ⊤ := F.eventually_top'

instance : PartialOrder (State L) := PartialOrder.lift _ DFunLike.coe_injective

lemma le_def : F ≤ G ↔ ∀ i, F i ≤ G i := Iff.rfl

def map (f : BoundedOrderHom L M) : State M where
  toFun i := f (F i)
  mono' := f.monotone.comp F.mono
  eventually_bot' := F.eventually_bot.mono fun _ h => by rw [h, map_bot]
  eventually_top' := F.eventually_top.mono fun _ h => by rw [h, map_top]

@[simp] lemma map_apply (f : BoundedOrderHom L M) (i) : F.map f i = f (F i) := rfl

lemma map_mono (f : BoundedOrderHom L M) : Monotone (map · f) :=
  fun _ _ h i => f.monotone (h i)

def isoHom (e : L ≃o M) : BoundedOrderHom L M :=
  ⟨⟨e, e.monotone⟩, e.map_top, e.map_bot⟩

def liftIso (e : L ≃o M) : State L ≃o State M where
  toFun G := G.map (isoHom e)
  invFun G := G.map (isoHom e.symm)
  left_inv _ := ext _ _ fun _ => e.symm_apply_apply _
  right_inv _ := ext _ _ fun _ => e.apply_symm_apply _
  map_rel_iff' := forall_congr' fun _ => e.le_iff_le

@[simp] lemma liftIso_apply (e : L ≃o M) (i) : liftIso e F i = e (F i) := rfl

def shift (c : ℤ) : State L where
  toFun i := F (i+c)
  mono' := fun _ _ h => F.mono (by omega)
  eventually_bot' := (tendsto_atBot_add_const_right _ c tendsto_id).eventually F.eventually_bot
  eventually_top' := (tendsto_atTop_add_const_right _ c tendsto_id).eventually F.eventually_top

@[simp] lemma shift_apply (c i) : F.shift c i = F (i+c) := rfl
@[simp] lemma shift_zero : F.shift 0 = F := by ext; simp

lemma shift_shift (c d) : (F.shift c).shift d = F.shift (c+d) := by
  ext; simp [add_assoc, add_comm c d]

lemma shift_mono : Monotone F.shift := fun _ _ h _ => F.mono (by omega)

lemma le_shift {c : ℤ} (hc : 0 ≤ c) : F ≤ F.shift c := by simpa using F.shift_mono hc

lemma shift_le_shift {F G : State L} (h : F ≤ G) (c) : F.shift c ≤ G.shift c :=
  fun _ => h _

lemma shift_le_iff (c) : F.shift c ≤ G ↔ F ≤ G.shift (-c) := by
  constructor
  · intro h
    simpa [shift_shift] using shift_le_shift h (-c)
  · intro h
    simpa [shift_shift] using shift_le_shift h c

def ref : State L where
  toFun i := if 0 ≤ i then ⊤ else ⊥
  mono' := by intro i j hij; dsimp; split_ifs <;> simp; omega
  eventually_bot' := (eventually_lt_atBot 0).mono fun _ h => ite_eq_right (not_le_of_gt h)
  eventually_top' := (eventually_ge_atTop 0).mono fun _ h => ite_eq_left h

lemma ref_apply (i) : (ref : State L) i = if 0 ≤ i then ⊤ else ⊥ := rfl

@[simp] lemma map_ref (f : BoundedOrderHom L M) : ref.map f = ref := by
  ext; rw [map_apply, ref_apply, ref_apply]; split_ifs <;> simp

lemma finite (v : L → ℝ) (hb : v ⊥ = 0) (ht : v ⊤ = 0) :
    HasFiniteSupport (fun i => v (F i)) :=
  finite_support (F.eventually_bot.mono fun _ h => by rw [h, hb])
    (F.eventually_top.mono fun _ h => by rw [h, ht])

lemma finite_sub (ρ : L → ℝ) : HasFiniteSupport (fun i => ρ (F i) - ρ (G i)) :=
  finite_support
    ((F.eventually_bot.and G.eventually_bot).mono fun _ h => by rw [h.1,h.2,sub_self])
    ((F.eventually_top.and G.eventually_top).mono fun _ h => by rw [h.1,h.2,sub_self])

def tr (ρ : L → ℝ) : ℝ :=
  ∑ᶠ i, (ρ (F i) - ρ (ref i))

lemma tr_eq (ρ : L → ℝ) (hb : ρ ⊥ = 0) (ht : ρ ⊤ = 0) : F.tr ρ = ∑ᶠ i, ρ (F i) := by
  unfold tr
  exact finsum_congr fun i => by rw [ref_apply]; split_ifs <;> simp [hb, ht]

@[simp] lemma tr_ref (ρ : L → ℝ) : ref.tr ρ = 0 := by simp [tr]

lemma tr_mono {ρ : L → ℝ} (h : Monotone ρ) : Monotone (tr · ρ) :=
  fun F G hFG => finsum_le_finsum (F.finite_sub ..) (G.finite_sub ..)
    fun i => by gcongr; exact h (hFG i)

lemma tr_sub (ρ : L → ℝ) :
    F.tr ρ - G.tr ρ = ∑ᶠ i, (ρ (F i) - ρ (G i)) := by
  rw [tr,tr, ← finsum_sub_distrib (F.finite_sub ..) (G.finite_sub ..)]
  exact finsum_congr fun _ => by abel

lemma tr_map (ρ : M → ℝ) (f : BoundedOrderHom L M) :
    (F.map f).tr ρ = F.tr (fun x => ρ (f x)) := by
  unfold tr
  rw [← map_ref f]
  rfl

lemma tr_map_scale (ρ : L → ℝ) (σ : M → ℝ) (f : BoundedOrderHom L M)
    (c : ℝ) (h : ∀ x, σ (f x) - σ ⊥ = c * (ρ x - ρ ⊥)) :
    (F.map f).tr σ = c * F.tr ρ := by
  rw [tr_map, tr, tr, mul_finsum]
  exact finsum_congr fun i => by linarith [h (F i), h (ref i)]

lemma tr_shift_sub (ρ : L → ℝ) (c) :
    (F.shift c).tr ρ - (G.shift c).tr ρ = F.tr ρ - G.tr ρ := by
  rw [tr_sub,tr_sub]
  exact finsum_comp_equiv (Equiv.addRight c) (f := fun i => ρ (F i) - ρ (G i))

lemma tr_shift (ρ : L → ℝ) (c : ℤ) :
    (F.shift c).tr ρ = F.tr ρ + c * (ρ ⊤ - ρ ⊥) := by
  have href : (ref.shift 1).tr ρ = ρ ⊤ - ρ ⊥ := by
    rw [tr, finsum_eq_single _ (-1)]
    · simp [ref_apply]
    · intro i hi
      simp only [shift_apply, ref_apply, show (0 ≤ i + 1) = (0 ≤ i) by exact propext (by omega),
        sub_self]
  have step (z : ℤ) :
      (F.shift (z+1)).tr ρ = (F.shift z).tr ρ + (ρ ⊤ - ρ ⊥) := by
    have := tr_shift_sub (F.shift z) ref ρ 1
    rw [shift_shift, href, tr_ref] at this
    linarith
  induction c using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ i _ ih =>
    rw [step, ih]
    push_cast
    linarith
  | pred i _ ih =>
    have := step (i-1)
    rw [sub_add_cancel, ih] at this
    push_cast
    linarith

end
variable {L M : Type*} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
  (F G J : State L)

def supState : State L where
    toFun := fun i => F i ⊔ G i
    mono' := fun _ _ h => sup_le_sup (F.mono h) (G.mono h)
    eventually_bot' := (F.eventually_bot.and G.eventually_bot).mono fun _ h => by
      rw [h.1,h.2,sup_idem]
    eventually_top' := F.eventually_top.mono fun _ h => by rw [h, top_sup_eq]

def infState : State L where
    toFun := fun i => F i ⊓ G i
    mono' := fun _ _ h => inf_le_inf (F.mono h) (G.mono h)
    eventually_bot' := F.eventually_bot.mono fun _ h => by rw [h, bot_inf_eq]
    eventually_top' := (F.eventually_top.and G.eventually_top).mono fun _ h => by
      rw [h.1,h.2,inf_idem]

instance : Lattice (State L) where
  sup := supState
  inf := infState
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h k i := sup_le (h i) (k i)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h k i := le_inf (h i) (k i)

@[simp] lemma sup_apply (i) : (F ⊔ G) i = F i ⊔ G i := rfl
@[simp] lemma inf_apply (i) : (F ⊓ G) i = F i ⊓ G i := rfl

variable (ρ : RankFn L) (σ : RankFn M)

lemma tr_sup_add_inf : (F ⊔ G).tr ρ + (F ⊓ G).tr ρ = F.tr ρ + G.tr ρ := by
  unfold tr
  rw [← finsum_add_distrib ((F ⊔ G).finite_sub ..) ((F ⊓ G).finite_sub ..),
    ← finsum_add_distrib (F.finite_sub ..) (G.finite_sub ..)]
  exact finsum_congr fun i => by rw [sup_apply, inf_apply]; linarith [ρ.modular (F i) (G i)]

def rank : RankFn (State L) :=
  ⟨(tr · ρ), tr_mono ρ.monotone, fun _ _ => tr_sup_add_inf _ _ ρ⟩

def d1 : ℝ := (F ⊔ G).tr ρ - (F ⊓ G).tr ρ

lemma d1_eq : F.d1 G ρ = ∑ᶠ i, (ρ (F i ⊔ G i) - ρ (F i ⊓ G i)) :=
  tr_sub (F ⊔ G) (F ⊓ G) _

lemma d1_nonneg : 0 ≤ F.d1 G ρ :=
  sub_nonneg.mpr (tr_mono ρ.monotone inf_le_sup)

@[simp] lemma d1_self : F.d1 F ρ = 0 := by simp [d1]

lemma d1_comm : F.d1 G ρ = G.d1 F ρ := by rw [d1,d1,sup_comm,inf_comm]

lemma d1_of_le {F G : State L} (h : F ≤ G) : F.d1 G ρ = G.tr ρ - F.tr ρ := by
  rw [d1,sup_eq_right.mpr h, inf_eq_left.mpr h]

lemma d1_triangle : F.d1 J ρ ≤ F.d1 G ρ + G.d1 J ρ := by
  have h : F ⊔ J ≤ (F ⊔ G) ⊔ (G ⊔ J) := sup_le_sup le_sup_left le_sup_right
  have k : G ≤ (F ⊔ G) ⊓ (G ⊔ J) := le_inf le_sup_right le_sup_left
  unfold d1
  linarith [tr_mono ρ.monotone h, tr_mono ρ.monotone k,
    tr_sup_add_inf (F ⊔ G) (G ⊔ J) ρ, tr_sup_add_inf F G ρ,
    tr_sup_add_inf G J ρ, tr_sup_add_inf F J ρ]

lemma d1_map_le (f : BoundedOrderHom L M)
    (c : ℝ) (h : ∀ x, σ (f x) - σ ⊥ = c * (ρ x - ρ ⊥)) :
    (F.map f).d1 (G.map f) σ ≤ c * F.d1 G ρ := by
  rw [d1,d1,mul_sub, ← tr_map_scale _ ρ σ f c h, ← tr_map_scale _ ρ σ f c h]
  exact sub_le_sub
    (tr_mono σ.monotone (sup_le (map_mono f le_sup_left) (map_mono f le_sup_right)))
    (tr_mono σ.monotone (le_inf (map_mono f inf_le_left) (map_mono f inf_le_right)))

lemma abs_tr_sub_le_shift {F G : State L} {c : ℤ}
    (h : F ≤ G.shift c) (k : G ≤ F.shift c) :
    |F.tr ρ - G.tr ρ| ≤ c * (ρ ⊤ - ρ ⊥) := by
  rw [abs_le]
  constructor <;> linarith [tr_mono ρ.monotone h, tr_mono ρ.monotone k, F.tr_shift ρ c,
    G.tr_shift ρ c]

end State
end OAI.NumberTheory.Langlands.LatticeModifications.Walk
