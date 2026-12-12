module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Countable homotopy limits

The standard product-fiber construction for ℕ-towers of cochain complexes, strictly
functorial (also across universes). Maps from constant cones and projections into
the stages. Invariance under objectwise quasi-isomorphisms.

`holim.surjective_hPi`: Projection induces a surjection from holim cohomology to the
limit of cohomology. `holim.bijective_hPi`: when the cohomology *one degree down* is
Mittag-Leffler (`Stable`; e.g. finite groups), this is bijective. Uses the vanishing of
the derived inverse-limit obstruction (`ML.difference`, for towers of abelian groups).
-/

@[expose] public section
noncomputable section
open Function
universe u

namespace OAI.NumberTheory.Transcendence.Cx

/-! ## Mittag-Leffler -/

namespace holim
open CategoryTheory

variable {A : ℕ → Type u} {n m k : ℕ}

section
variable (f : ∀ n, A (n+1) → A n)

def seq : ℕᵒᵖ ⥤ Type u :=
  Functor.ofOpSequence (fun n => ↾(f n))

def ML : Prop :=
  (seq f).IsMittagLeffler

def step (h : n ≤ m) : A m → A n :=
  (seq f).map (homOfLE h).op

lemma step_self (x : A n) : step f (le_refl n) x = x := by
  change (seq f).map (𝟙 _) _ = _
  rw [CategoryTheory.Functor.map_id]
  rfl

lemma step_one (x : A (n+1)) : step f (Nat.le_succ n) x = f n x := by
  unfold step seq
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  rfl

lemma step_trans (h : n ≤ m) (j : m ≤ k) (x : A k) :
    step f (h.trans j) x = step f h (step f j x) := by
  change (seq f).map ((homOfLE j).op ≫ (homOfLE h).op) _ = _
  rw [Functor.map_comp]
  rfl

lemma step_succ (h : n ≤ m) (x : A (m+1)) :
    step f (Nat.le_succ_of_le h) x = step f h (f m x) := by
  rw [step_trans f h (Nat.le_succ m), step_one]

lemma ml_iff : ML f ↔ ∀ n, ∃ m, ∃ h : n ≤ m, ∀ k (j : m ≤ k),
    Set.range (step f h) ⊆ Set.range (step f (h.trans j)) := by
  rw [ML, (seq f).isMittagLeffler_iff_subset_range_comp]
  constructor
  · intro h n
    obtain ⟨⟨m⟩, i, hi⟩ := h ⟨n⟩
    exact ⟨m, leOfHom i.unop, fun _ j => hi (homOfLE j).op⟩
  · rintro h ⟨n⟩
    obtain ⟨m, i, hi⟩ := h n
    exact ⟨⟨m⟩, (homOfLE i).op, fun {_} j => hi _ (leOfHom j.unop)⟩

lemma ml_of_finite [∀ n, Finite (A n)] : ML f := by
  let : ∀ j, Finite ((seq f).obj j) := fun _ => ‹∀ n, Finite (A n)› _
  exact (seq f).isMittagLeffler_of_exists_finite_range fun j =>
    ⟨j, 𝟙 _, Set.toFinite _⟩
end

lemma ML.solution {f : ∀ n, A (n+1) → A n} [∀ n, Nonempty (A n)] (h : ML f) :
    ∃ x : ∀ n, A n, ∀ n, f n (x (n+1)) = x n := by
  let : ∀ j, Nonempty ((seq f).obj j) := fun _ => ‹∀ n, Nonempty (A n)› _
  choose up hup using fun n => (seq f).surjective_toEventualRanges h
    (homOfLE (Nat.le_succ n)).op
  obtain ⟨a⟩ := (seq f).toEventualRanges_nonempty h ⟨0⟩
  let x (n : ℕ) : (seq f).toEventualRanges.obj ⟨n⟩ := Nat.rec a up n
  refine ⟨fun n => (x n).1, fun n => ?_⟩
  exact (step_one f (n := n) (x (n + 1)).1).symm.trans
    (congrArg Subtype.val (hup n (x n)))

lemma ML.difference [∀ n, AddCommGroup (A n)]
    (f : ∀ n, A (n+1) →+ A n) (h : ML (fun n => ⇑(f n))) (b : ∀ n, A n) :
    ∃ x : ∀ n, A n, ∀ n, x n - f n (x (n+1)) = b n := by
  let g n a := b n + f n a
  have diff {n m} (i : n ≤ m) (x y : A m) :
      step g i x - step g i y = step (fun n => ⇑(f n)) i (x - y) := by
    induction i with
    | refl => simp [step_self]
    | @step m i ih =>
      rw [step_succ _ i, step_succ _ i, ih, step_succ _ i]
      simp [g]
  have hg : ML g := by
    rw [ml_iff] at h ⊢
    intro n
    obtain ⟨m, i, hi⟩ := h n
    refine ⟨m, i, ?_⟩
    rintro k j _ ⟨a, rfl⟩
    obtain ⟨x, hx⟩ := hi k j ⟨a - step g j 0, rfl⟩
    refine ⟨x, ?_⟩
    apply (sub_left_inj (a := step g (i.trans j) 0)).mp
    rw [diff, sub_zero, hx, ← diff, ← step_trans]
  obtain ⟨x, hx⟩ := hg.solution
  exact ⟨x, fun n => sub_eq_iff_eq_add.mpr (hx n).symm⟩

variable {f : ∀ n, A (n+1) → A n} {B : ℕ → Type*} {g : ∀ n, B (n+1) → B n}
  {u : ∀ n, A n → B n}

lemma step_comm (comm : ∀ n a, g n (u (n+1) a) = u n (f n a)) (j : n ≤ m) (a : A m) :
    step g j (u m a) = u n (step f j a) := by
  induction j with
  | refl => simp [step_self]
  | step j ih => rw [step_succ _ j, comm, ih, step_succ _ j]

lemma ml_iff_of_bijective (comm : ∀ n a, g n (u (n+1) a) = u n (f n a))
    (bij : ∀ n, Bijective (u n)) : ML f ↔ ML g := by
  have image {n m} (j : n ≤ m) : u n '' Set.range (step f j) = Set.range (step g j) := by
    rw [← (bij m).2.range_comp (step g j), ← Set.range_comp]
    exact congrArg Set.range (funext (step_comm comm j)).symm
  simp_rw [ml_iff, ← image, Set.image_subset_image_iff (bij _).1]

/-- Stabilization passes to additively generated systems. E.g. to a system of tensor
products with fixed left factor (use tensor induction for `gen`). -/
lemma ML.generate [∀ n, AddCommMonoid (B n)] (g : ∀ n, B (n+1) →+ B n)
    (h : ML f) {S : Type*} (u : S → ∀ n, A n → B n)
    (comm : ∀ s n a, g n (u s (n+1) a) = u s n (f n a))
    (gen : ∀ n (P : B n → Prop), P 0 → (∀ s a, P (u s n a)) →
      (∀ x y, P x → P y → P (x+y)) → ∀ x, P x) :
    ML (fun n => ⇑(g n)) := by
  let r n := ⇑(g n)
  have zero {n m} (j : n ≤ m) : step r j 0 = 0 := by
    induction j with
    | refl => rw [step_self]
    | step j ih => rw [step_succ _ j, show r _ 0 = 0 from map_zero (g _), ih]
  have add {n m} (j : n ≤ m) (c d : B m) : step r j (c+d) = step r j c + step r j d := by
    induction j with
    | refl => simp [step_self]
    | @step m j ih =>
      simp_rw [step_succ _ j]
      rw [show r m (c+d) = r m c + r m d from map_add (g m) _ _, ih]
  rw [ml_iff] at h ⊢
  intro n
  obtain ⟨m, i, hi⟩ := h n
  refine ⟨m, i, ?_⟩
  rintro k j _ ⟨b, rfl⟩
  revert b
  apply gen m
  · exact ⟨0, (zero _).trans (zero _).symm⟩
  · intro s a
    obtain ⟨c, hc⟩ := hi k j ⟨a, rfl⟩
    exact ⟨u s k c, by rw [step_comm (comm s), hc, step_comm (comm s)]⟩
  · rintro x y ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c+d, (add _ _ _).trans ((congrArg₂ (·+·) hc hd).trans
      (add i _ _).symm)⟩

end holim

/-! ## Homotopy limit -/

variable {X : ℕ → Cx} {Y : ℕ → Cx}
    (t : ∀ n, X (n+1) ⟶ₖ X n) (s : ∀ n, Y (n+1) ⟶ₖ Y n) {i : ℤ}

/-- One minus shift on the product complex. -/
def holim.diff : pi X ⟶ₖ pi X :=
  pi.lift fun n => pi.π X n - (t n).comp (pi.π X (n+1))

/-- Countable homotopy limit as mapping fiber. -/
@[implicit_reducible] def holim : Cx := fiber (holim.diff t)

namespace holim

def π (n : ℕ) : holim t ⟶ₖ X n := (pi.π X n).comp (fiber.π (diff t))

section Lift
variable {B : Cx} (f : ∀ n, B ⟶ₖ X n)
  (hf : ∀ n, (t n).comp (f (n+1)) = f n)

/-- Into the homotopy limit from a strictly commuting cone. -/
def lift (hf : ∀ n, (t n).comp (f (n+1)) = f n) :
    B ⟶ₖ holim t :=
  fiber.lift (pi.lift f) (Homotopy.ofEq (by
    ext j x n
    simp [diff, sub_eq_zero]
    exact congrArg (fun u => u.f j x) (hf n).symm))

lemma π_lift (n) : (π t n).comp (lift t f hf) = f n := rfl

lemma π_lift_H (n) (x : B.H i) : (π t n).H i ((lift t f hf).H i x) = (f n).H i x := by
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, π_lift]

end Lift

section Map
variable (f : ∀ n, X n ⟶ₖ Y n)
  (hf : ∀ n, (s n).comp (f (n+1)) = (f n).comp (t n))

def map (hf : ∀ n, (s n).comp (f (n+1)) = (f n).comp (t n)) :
    holim t ⟶ₖ holim s :=
  fiber.map (pi.map f) (pi.map f) (by
    ext j x n
    simp [diff]
    exact congrArg (fun u => u.f j (pi.eval (n+1) x)) (hf n))

lemma π_map (n) : (π s n).comp (map t s f hf) = (f n).comp (π t n) := rfl

lemma π_map_H (n) (x : (holim t).H i) :
    (π s n).H i ((map t s f hf).H i x) = (f n).H i ((π t n).H i x) := by
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, π_map, Hom.comp_H, AddMonoidHom.comp_apply]

lemma map_id : map t t (fun _ => Hom.id _) (fun _ => rfl) = Hom.id _ := rfl

lemma map_comp {Z : ℕ → Cx} (r : ∀ n, Z (n+1) ⟶ₖ Z n) (g : ∀ n, Y n ⟶ₖ Z n)
    (hg : ∀ n, (r n).comp (g (n+1)) = (g n).comp (s n)) :
    map t r (fun n => (g n).comp (f n))
      (fun n => by rw [← Hom.comp_assoc, hg, Hom.comp_assoc, hf, ← Hom.comp_assoc]) =
      (map s r g hg).comp (map t s f hf) := rfl

lemma qiso_map (q : ∀ n, (f n).Qiso) :
    (map t s f hf).Qiso :=
  fiber.qiso_map _ (pi.qiso_map q) (pi.qiso_map q)

end Map

/-! ## Cohomology -/

lemma π_diff_H (x : (pi X).H i) (n) :
    (pi.π X n).H i ((diff t).H i x) =
      (pi.π X n).H i x - (t n).H i ((pi.π X (n+1)).H i x) := by
  simp [diff]

lemma π_compat (x : (holim t).H i) (n) :
    (t n).H i ((π t (n+1)).H i x) = (π t n).H i x := by
  dsimp only [π]
  simp_rw [Hom.comp_H, AddMonoidHom.comp_apply]
  symm
  rw [← sub_eq_zero, ← π_diff_H, ((fiber.les (diff t)).mid i _).mpr ⟨x,rfl⟩, map_zero]

/-- Compatible systems of cohomology classes. -/
def systems (i : ℤ) : AddSubgroup (∀ n, (X n).H i) where
  carrier := {x | ∀ n, (t n).H i (x (n+1)) = x n}
  zero_mem' n := map_zero _
  add_mem' hx hy n := by rw [Pi.add_apply, Pi.add_apply, map_add, hx n, hy n]
  neg_mem' hx n := by rw [Pi.neg_apply, Pi.neg_apply, map_neg, hx n]

def hPi (i : ℤ) : (holim t).H i →+ systems t i :=
  (AddMonoidHom.pi fun n => (π t n).H i).codRestrict _ (fun x => π_compat t x)

lemma hPi_apply (x : (holim t).H i) (n) : (hPi t i x).val n = (π t n).H i x := rfl

lemma surjective_hPi (i : ℤ) : Surjective (hPi t i) := by
  rintro ⟨x, hx⟩
  obtain ⟨y, rfl⟩ := (pi.HEquiv X i).surjective x
  have : (diff t).H i y = 0 := by
    refine pi.H_ext fun n => ?_
    rw [π_diff_H, map_zero, sub_eq_zero]
    exact (hx n).symm
  obtain ⟨z, rfl⟩ := ((fiber.les (diff t)).mid i y).mp this
  refine ⟨z, Subtype.ext (funext fun n => ?_)⟩
  simp [hPi_apply, π]

def Stable (i : ℤ) : Prop := ML (A := fun n => (X n).H i) (fun n => ⇑((t n).H i))

lemma stable_of_finite [∀ n, Finite ((X n).H i)] : Stable t i := ml_of_finite _

lemma stable_iff (f : ∀ n, X n ⟶ₖ Y n)
    (hf : ∀ n, (s n).comp (f (n+1)) = (f n).comp (t n)) (q : ∀ n, (f n).Qiso) :
    Stable t i ↔ Stable s i :=
  ml_iff_of_bijective (fun n x => by
    rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, hf, Hom.comp_H, AddMonoidHom.comp_apply])
    (fun n => q n i)

lemma surjective_diff_H (h : Stable t i) : Surjective ((diff t).H i) := by
  intro x
  obtain ⟨a, ha⟩ := ML.difference (A := fun n => (X n).H i)
    (fun n => (t n).H i) h (pi.HEquiv X i x)
  obtain ⟨y, rfl⟩ := (pi.HEquiv X i).surjective a
  exact ⟨y, pi.H_ext fun n => (π_diff_H ..).trans (ha n)⟩

lemma bijective_hPi (h : Stable t (i-1)) : Bijective (hPi t i) := by
  refine ⟨?_, surjective_hPi t i⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  have : (fiber.π (diff t)).H i x = 0 := by
    refine pi.H_ext fun n => ?_
    rw [map_zero, ← AddMonoidHom.comp_apply, ← Hom.comp_H]
    exact congrArg (fun y => y.val n) hx
  obtain ⟨a, rfl⟩ := ((fiber.les (diff t)).left (sub_add_cancel i 1) x).mp this
  exact ((fiber.les (diff t)).right _ a).mpr (surjective_diff_H t h a)

lemma H_ext (h : Stable t (i-1)) {x y : (holim t).H i}
    (w : ∀ n, (π t n).H i x = (π t n).H i y) : x = y :=
  (bijective_hPi t h).1 (Subtype.ext (funext w))

end holim
end OAI.NumberTheory.Transcendence.Cx
