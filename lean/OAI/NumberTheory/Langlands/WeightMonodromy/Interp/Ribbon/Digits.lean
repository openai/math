module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Block
public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Recode
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Codec

/-!
# Prefix-compatible recoding

A shear congruent to identity mod p can be transferred to a triangular
permutation of p-digit panels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Ribbon

open GaloisReciprocity Tiles Block

variable {p m k : ℕ}

lemma red_zero (h : k ≤ m) (x : D p m) :
    red h x = 0 ↔ (p : D p m)^k ∣ x := by
  constructor
  · obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
    rw [map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd]
    rintro ⟨w,rfl⟩
    exact ⟨w,by rw [Int.cast_mul,Int.cast_natCast,Nat.cast_pow]⟩
  · rintro ⟨y,rfl⟩
    rw [map_mul, ← Nat.cast_pow, map_natCast, ZMod.natCast_self, zero_mul]

lemma red_eq (h : k ≤ m) (x y : D p m) :
    red h x = red h y ↔ (p : D p m)^k ∣ x-y := by
  rw [← red_zero h,map_sub,sub_eq_zero]

variable [NeZero p]

def peel (x : D p m) (i : Fin m) : D p 1 :=
  (Classical.ofNonempty : Block.Section p i 1).hi (red i.isLt x)

lemma peel_eq {x y : D p m} (i : Fin m) (h : (p : D p m)^(i.val+1) ∣ x-y) :
    peel x i = peel y i := congrArg _ ((red_eq i.isLt x y).mpr h)

lemma peel_split {x y : D p m} (h : k ≤ m)
    (e : ∀ i : Fin m, i.val < k → peel x i = peel y i) :
    (p : D p m)^k ∣ x-y := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h' : k ≤ m := by omega
    have low := (red_eq h' x y).mpr (ih h' fun i g => e i (by omega))
    let S : Block.Section p k 1 := Classical.ofNonempty
    apply (red_eq h x y).mp
    apply S.merge.symm.injective
    have r (z : D p m) : lo k 1 (red h z) = red h' z := by
      obtain ⟨w,rfl⟩ := ZMod.intCast_surjective z
      simp
    rw [S.split,S.split,r,r]
    exact Prod.ext low (e ⟨k,h⟩ (by simp))

lemma peel_injective : Function.Injective (peel (p := p) (m := m)) := by
  intro x y eq
  have := peel_split (k := m) le_rfl (fun i _ => congrFun eq i)
  rwa [← Nat.cast_pow,ZMod.natCast_self,zero_dvd_iff,sub_eq_zero] at this

variable {ι : Type} [Fintype ι]

def pane (p m : ℕ) [NeZero p] : Panel :=
  ⟨m,Lab.ofFinite (D p 1),finiteKit.unit⟩

lemma card_pane (p m : ℕ) [NeZero p] :
    Nat.card ((pane p m).cells ι) = (p^m) ^ Fintype.card ι := by
  change Nat.card (Fin m → ι → ZMod (p^1)) = _
  rw [Nat.card_fun,Nat.card_fin,Nat.card_fun,Nat.card_eq_fintype_card,
    ZMod.card,Nat.card_eq_fintype_card,pow_one,pow_right_comm]


def ribbon : (ι → D p m) ≃ (pane p m).cells ι :=
  Equiv.ofBijective (fun x k i => peel (x i) k) (by
    classical
    let := Fintype.ofFinite ((pane p m).cells ι)
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩
    · intro x y e
      funext i
      exact peel_injective (funext fun k => congrFun (congrFun e k) i)
    · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_pane,
        Nat.card_fun,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
      simp [D,ZMod.card])

lemma ribbon_project (s : Side) (j : ι)
    [Fintype {i // Panel.needed s j i}] (x : ι → D p m) :
    ribbon.symm ((pane p m).project s j (ribbon x)) = fun i => x i.1 :=
  ribbon.symm_apply_eq.mpr rfl

def perm (u : Equiv.Perm (ι → D p m)) : Equiv.Perm ((pane p m).cells ι) :=
  (ribbon.symm.trans u).trans ribbon

lemma perm_ribbon (u : Equiv.Perm (ι → D p m)) (x) :
    perm u (ribbon x) = ribbon (u x) := by simp [perm]

private lemma reverse {α : Type} [Finite α] (r : α → α → Prop) (f : Equiv.Perm α)
    (h : ∀ x y, r x y → r (f x) (f y)) (x y : α) :
    r (f x) (f y) ↔ r x y := by
  let R := {t : α × α // r t.1 t.2}
  let g : R → R := fun t => ⟨(f t.val.1, f t.val.2), h _ _ t.property⟩
  have inj : Function.Injective g :=
    fun _ _ e => Subtype.ext ((f.prodCongr f).injective (congrArg Subtype.val e))
  refine ⟨fun e => ?_, h x y⟩
  obtain ⟨⟨z,rz⟩,ez⟩ := Finite.surjective_of_injective inj ⟨(f x, f y),e⟩
  have : z = (x,y) := (f.prodCongr f).injective (congrArg Subtype.val ez)
  subst z
  exact rz

theorem triangle {u : Equiv.Perm (ι → D p m)} (hu : Recode.Triangular (p : D p m) u) :
    (pane p m).Triangle (perm u) := by
  intro q hq
  refine reverse (fun x y : (pane p m).cells ι => ∀ k i, q k i → x k i = y k i) (perm u) ?_
  intro x y
  obtain ⟨a,rfl⟩ := ribbon.surjective x
  obtain ⟨b,rfl⟩ := ribbon.surjective y
  rw [perm_ribbon,perm_ribbon]
  intro e k i h
  have low j := peel_split k.isLt.le (fun l lt => show peel (a j) l = peel (b j) l from
    e l j (hq k i h l lt j))
  have eq : (p : D p m)^(k.val+1) ∣ a i - b i := by
    apply peel_split k.isLt
    intro l lt
    apply e l i
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp lt) with g | g
    · exact hq k i h l g i
    · have : l = k := Fin.ext g
      rwa [this]
  apply peel_eq
  have := dvd_add (hu k.val a b low i) eq
  rwa [show (u a i - a i) - (u b i - b i) + (a i - b i) = u a i - u b i from by abel] at this

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Ribbon
