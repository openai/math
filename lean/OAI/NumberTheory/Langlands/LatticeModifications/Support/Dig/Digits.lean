module

public import OAI.NumberTheory.Langlands.LatticeModifications.Support.Stride
public import OAI.NumberTheory.Langlands.LatticeModifications.RelCoord
import OAI.NumberTheory.Langlands.LatticeModifications.JetFil

/-!
# Splitting positive congruence levels one raw digit at a time
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support
open AG Higher Space _root_.CategoryTheory _root_.Topology
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z W T : Space k}

namespace Dig
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : Type}

local notation "L" => AffSpace (pt k) Unit

section collect
variable {I : Type} {G : Space k} [Gr G]

lemma collect [Finite I] (H N : Subgroup G.BasePts)
    (q : I → (G ⟶ L)) (w : I → (L ⟶ G))
    (mem : ∀ i t, ptFn (w i) t ∈ H)
    (sec : ∀ i t, ptFn (q i) (ptFn (w i) t) = t)
    (orth : ∀ i j, i ≠ j → ∀ t, ptFn (q i) (ptFn (w j) t) = ptFn (q i) 1)
    (left : ∀ i, ∀ c ∈ H, ∀ x ∈ H, ∀ y ∈ H, ptFn (q i) (c*x) = ptFn (q i) (c*y) ↔
      ptFn (q i) x = ptFn (q i) y)
    (right : ∀ i, ∀ c ∈ H, ∀ x ∈ H, ∀ y ∈ H, ptFn (q i) (x*c) = ptFn (q i) (y*c) ↔
      ptFn (q i) x = ptFn (q i) y)
    (ker : ∀ x, x ∈ N ↔ x ∈ H ∧ ∀ i, ptFn (q i) x = ptFn (q i) 1)
    (s : Splits N) :
    Splits H := by
  let f i := ptFn (q i)
  let K (J : Set I) : Subgroup G.BasePts :=
    { carrier := {x | x ∈ H ∧ ∀ i ∉ J, f i x = f i 1}
      one_mem' := ⟨H.one_mem, fun _ _ => rfl⟩
      mul_mem' := by
        rintro x y ⟨hx, a⟩ ⟨hy, b⟩
        refine ⟨H.mul_mem hx hy, fun i hi => ?_⟩
        have e := (left i x hx y hy 1 H.one_mem).mpr (b i hi)
        rw [mul_one] at e
        exact e.trans (a i hi)
      inv_mem' := by
        rintro x ⟨hx, a⟩
        refine ⟨H.inv_mem hx, fun i hi => ?_⟩
        apply (left i x hx _ (H.inv_mem hx) _ H.one_mem).mp
        rw [mul_one, mul_inv_cancel]
        exact (a i hi).symm }
  suffices ∀ J : Set I, J.Finite → Splits (K J) by
    have e : K Set.univ = H := SetLike.ext fun x => by
      change x ∈ H ∧ (∀ i ∉ (Set.univ : Set I), f i x = f i 1) ↔ _
      simp
    exact e ▸ this _ (Set.finite_univ)
  intro J h
  induction J, h using Set.Finite.induction_on with
  | empty =>
    have e : K ∅ = N := SetLike.ext fun x => by
      change x ∈ H ∧ (∀ i ∉ (∅ : Set I), f i x = f i 1) ↔ _
      simp [f, ker]
    exact e.symm ▸ s
  | @insert i J hi _ ih =>
    have step (x) : x ∈ K J ↔ x ∈ K (insert i J) ∧ ptFn (q i) x = ptFn (q i) 1 := by
      constructor
      · intro h
        exact ⟨⟨h.1, fun j hj => h.2 j (fun a => hj (.inr a))⟩, h.2 i hi⟩
      · rintro ⟨⟨hx, a⟩, b⟩
        refine ⟨hx, fun j hj => ?_⟩
        by_cases e : j = i
        · exact e.symm ▸ b
        · exact a j (by simp [e, hj])
    refine .step ⟨fun x hx => ((step x).mp hx).1, ptFn (q i), ptFn (w i),
      .of _, .of _, fun t => ⟨mem i t, fun j hj =>
        orth j i (fun e => hj (.inl e)) t⟩, sec i, ?_, ?_⟩ ih
    · intro x y hx hy
      rw [step, and_iff_right ((K _).mul_mem ((K _).inv_mem hx) hy)]
      simpa [eq_comm] using (left i _ (H.inv_mem hx.1) _ hy.1 _ hx.1).symm
    · intro x y hx hy
      rw [step, and_iff_right ((K _).mul_mem hx ((K _).inv_mem hy))]
      simpa using (right i _ (H.inv_mem hy.1) _ hx.1 _ hy.1).symm

end collect

variable {m : ℕ∞}

local notation "J" => jet p k n E

variable (p k n E) in
def K {l : ℕ∞} (e : l ≤ m) : Subgroup (J m).BasePts :=
  ((jet.lower_isHom e).hom _).ker

lemma sq_zero {l : ℕ} (h : 0 < l) [CharP k p] [PerfectRing k p]
    (e : (l : ℕ∞) ≤ (l+1 : ℕ)) {x y : JetRing p (l+1 : ℕ) k}
    (hx : JetRing.lower e x = 0) (hy : JetRing.lower e y = 0) : x*y = 0 := by
  obtain ⟨x, rfl⟩ := JetRing.of_surjective x
  obtain ⟨y, rfl⟩ := JetRing.of_surjective y
  rw [JetRing.lower_of, JetRing.of_eq_zero_iff_dvd] at hx hy
  rw [← map_mul, JetRing.of_eq_zero_iff_dvd]
  exact (pow_dvd_pow _ (by omega : l+1 ≤ l+l)).trans (by rw [pow_add]; exact mul_dvd_mul hx hy)

section band
variable {l : ℕ}
local notation "l₁" => ((l+1 : ℕ) : ℕ∞)

def entry (x : (J l₁).BasePts) (i : E) :
    Matrix (Fin n) (Fin n) (JetRing p l₁ k) :=
  (x i).val

lemma low (e : (l : ℕ∞) ≤ l₁) (x : (J l₁).BasePts) (h : x ∈ K k p n E e)
    (i a b) : JetRing.lower e (entry x i a b) = JetRing.lower e (entry (1 : (J l₁).BasePts) i a b) :=
  congrArg (fun z : (J l).BasePts => (z i).val a b)
    (show ptFn (jet.lower e) x = ptFn (jet.lower e) 1 from
      (show ptFn (jet.lower e) x = 1 from h).trans (show ptFn (jet.lower e) 1 = 1 from
        (K k p n E e).one_mem).symm)

lemma carry (h : 0 < l) [CharP k p] [PerfectRing k p]
    (e : (l : ℕ∞) ≤ l₁) {x y : (J l₁).BasePts}
    (hx : x ∈ K k p n E e) (hy : y ∈ K k p n E e) (i a b) :
    entry (x*y) i a b = entry x i a b + entry y i a b - entry (1 : (J l₁).BasePts) i a b := by
  suffices em : entry x i * entry y i = entry x i + entry y i - 1 from
    congrArg (fun z => z a b) em
  have z : (entry x i - 1)*(entry y i - 1) = 0 := by
    apply Matrix.ext
    intro c d
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun t _ => sq_zero h e ?_ ?_
    · rw [Matrix.sub_apply, map_sub, low e x hx]
      exact sub_self _
    · rw [Matrix.sub_apply, map_sub, low e y hy]
      exact sub_self _
  rw [sub_mul, mul_sub, one_mul, mul_one, sub_eq_zero] at z
  exact (sub_eq_iff_eq_add.mp z).trans (by rw [add_comm _ (entry x i), add_sub_assoc])

local notation "D" => jet.Digits n E l l₁

variable (p k) in
def dig (d : D) : J l₁ ⟶ L where
  app x := ((), fun _ => jet.digits l x d)
  naturality _ _ := Prod.ext rfl (funext fun _ => jet.digits_map ..)

lemma read_dig (e : (l : ℕ∞) ≤ l₁) {x y : (J l₁).BasePts}
    (hx : x ∈ K k p n E e) (hy : y ∈ K k p n E e) (d : D) :
    ptFn (dig k p d) x = ptFn (dig k p d) y ↔
      entry x d.1 d.2.1 d.2.2.1 = entry y d.1 d.2.1 d.2.2.1 := by
  rcases d with ⟨i, a, b, t⟩
  change _ ↔ entry x i a b = entry y i a b
  constructor
  · intro h
    apply JetRing.ext
    intro j hj
    by_cases e' : (j : ℕ∞) < l
    · rw [← JetRing.coeff_lower e _ j e', ← JetRing.coeff_lower e (entry y i a b) j e',
        low e x hx, low e y hy]
    · have : j = t.val := by
        have t1 : l ≤ t.val := by exact_mod_cast t.2.1
        have t2 : t.val < l + 1 := by exact_mod_cast t.2.2
        have : ¬ j < l := by exact_mod_cast e'
        have : j < l + 1 := by exact_mod_cast hj
        omega
      subst j
      exact congrArg (fun z => z.2 ()) h
  · intro h
    exact Prod.ext rfl (funext fun _ => congrArg (fun z => JetRing.coeff z t.val t.2.2) h)

open scoped Classical

variable (k p) in
def put (d : D) : L ⟶ AffSpace (J l) D where
  app {A} x := (1, fun i => if i = d then x.2 () else jet.digits l (1 : J l₁ A) i)
  naturality {A B} f x := by
    refine Prod.ext (Gr.base_one _ _).symm (funext fun i => ?_)
    change (if i = d then f (x.2 ()) else _) = f (if i = d then x.2 () else _)
    split
    · rfl
    · rw [← jet.digits_map, Gr.base_one]
lemma step (h : 0 < l) [CharP k p] [PerfectRing k p] [Finite E]
    (e : (l : ℕ∞) ≤ l₁) (t : l₁ ≤ m) (s : Splits (K k p n E t)) :
    Splits (K k p n E (e.trans t)) := by
  have h0 : (0 : ℕ∞) < l := by exact_mod_cast h
  let r := jet.relCoord p k n E e
  have : IsIso r := jet.relCoord_isIso _ _ _ _ h0 e
  let w (d : D) := put k p d ≫ inv r ≫ jet.lift (h0.trans_le e) m
  let q (d : D) := jet.lower t ≫ dig k p d
  let f : (J m).BasePts →* (J l₁).BasePts := (jet.lower_isHom t).hom _
  let g := K k p n E e
  have mem (x) : x ∈ K k p n E (e.trans t) ↔ f x ∈ g := by
    change ptFn (jet.lower (e.trans t)) x = 1 ↔ _
    rw [← jet.lower_comp t e]
    exact Iff.rfl
  have run (d x) : ptFn r (f (ptFn (w d) x)) = ptFn (put k p d) x := by
    change ptFn (((w d) ≫ jet.lower t) ≫ r) x = _
    dsimp only [w]
    rw [Category.assoc _ _ (jet.lower t), Category.assoc, Category.assoc _ _ (jet.lower t),
      jet.lift_lower, Category.comp_id, IsIso.inv_hom_id, Category.comp_id]
  have cell (i d x) :
      jet.digits l (f (ptFn (w d) x)) i = if i = d then x.2 () else jet.digits l (1 : (J l₁).BasePts) i :=
    congrArg (fun z => z.2 i) (run d x)
  refine collect _ _ q w ?_ ?_ ?_ ?_ ?_ ?_ s
  · exact fun d x => (mem _).mpr (congrArg Prod.fst (run d x))
  · intro d x
    refine Prod.ext (Subsingleton.elim ..) (funext fun _ => ?_)
    exact (cell d d x).trans (ite_eq_left rfl)
  · intro i d ne x
    change _ = ptFn (dig k p i) (f 1)
    rw [map_one]
    exact Prod.ext rfl (funext fun _ => (cell i d x).trans (ite_eq_right ne))
  · intro i c hc x hx y hy
    rw [mem] at hc hx hy
    change ptFn (dig k p i) (f (c * x)) = ptFn (dig k p i) (f (c * y)) ↔
      ptFn (dig k p i) (f x) = ptFn (dig k p i) (f y)
    rw [map_mul, map_mul, read_dig e (g.mul_mem hc hx) (g.mul_mem hc hy),
      read_dig e hx hy, carry h e hc hx, carry h e hc hy]
    simp
  · intro i c hc x hx y hy
    rw [mem] at hc hx hy
    change ptFn (dig k p i) (f (x * c)) = ptFn (dig k p i) (f (y * c)) ↔
      ptFn (dig k p i) (f x) = ptFn (dig k p i) (f y)
    rw [map_mul, map_mul, read_dig e (g.mul_mem hx hc) (g.mul_mem hy hc),
      read_dig e hx hy, carry h e hx hc, carry h e hy hc]
    simp
  · intro x
    rw [mem]
    change f x = 1 ↔ _ ∧ ∀ i, ptFn (dig k p i) (f x) = ptFn (dig k p i) (f 1)
    rw [map_one]
    constructor
    · intro e
      rw [e]
      exact ⟨g.one_mem, fun _ => rfl⟩
    · rintro ⟨hx, c⟩
      apply app_injective r
      refine Prod.ext ?_ (funext fun i => congrArg (fun z => z.2 ()) (c i))
      exact (show ptFn (jet.lower e) (f x) = 1 from hx).trans
        ((jet.lower_isHom e).one _).symm

end band

lemma splits [CharP k p] [PerfectRing k p] [Finite E] {l u : ℕ}
    (h : 0 < l) (e : (l : ℕ∞) ≤ u) :
    Splits (K k p n E e) := by
  have el : l ≤ u := by exact_mod_cast e
  induction el using Nat.decreasingInduction with
  | self =>
    have : K k p n E e = ⊥ := SetLike.ext fun x => by
      change ptFn (jet.lower e) x = 1 ↔ x = 1
      rw [jet.lower_refl]
      exact Iff.rfl
    rw [this]
    exact .bot
  | of_succ l h' ih =>
    have e' : ((l+1 : ℕ) : ℕ∞) ≤ u := by exact_mod_cast h'
    exact step h (by simp) e' (ih (by omega) e')

lemma splits_one [CharP k p] [PerfectRing k p] [Finite E] {u : ℕ} (e : (1 : ℕ∞) ≤ u) :
    Splits (K k p n E e) := by
  exact_mod_cast splits (p := p) (k := k) (n := n) (E := E) (by decide : 0 < 1) (by simpa using e : _ ≤ (u : ℕ∞))

end OAI.NumberTheory.Langlands.LatticeModifications.Support.Dig
