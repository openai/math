module

public import OAI.NumberTheory.Langlands.Equip
public import OAI.NumberTheory.Langlands.PagesProd
import OAI.NumberTheory.Langlands.Indep
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Active readings and lane exchange
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open Real _root_.Filter

@[expose] public section

/-- Active: y long, m hidden, z lanes. -/
abbrev Deck (Y I M : Type) := Y × M × (I → M)

variable {Y I M : Type}

/-- All lanes. -/
def chorus : Reading (Deck Y I M) := Reading.prod ⊥ (Reading.prod ⊥ ⊤)

/-- Omit a lane. -/
def omitted (i : I) : Reading (Deck Y I M) :=
  let p : Page (I → M) I := ⟨_, Equiv.refl _⟩
  Reading.prod ⊥ (Reading.prod ⊥ (p.read {i}ᶜ))

variable [AddCommGroup Y] [AddCommGroup M]
variable (d : M → Y) (h : M → I → M)

def key (w : Deck Y I M) :=
  (w.1 - d w.2.1, w.2.2 - h w.2.1)

private def mix : Deck Y I M ≃ (Y × (I → M)) × M where
  toFun w := (key d h w, w.2.1)
  invFun w := (w.1.1 + d w.2, w.2, w.1.2 + h w.2)
  left_inv w := by simp [key]
  right_inv w := by simp [key]

lemma key_equip : Equip (key d h) := (Equip.equiv (mix d h)).left

def veil : Reading (Deck Y I M) := (key_equip d h).read

lemma veil_same (x y) : (veil d h).part.same x y ↔ key d h x = key d h y := Iff.rfl

def solo (i : I) (σ : Equiv.Perm M) (m : M) (j : I) : M :=
  open Classical in if j = i then σ m else 0

variable [Finite Y] [Fintype I] [Finite M]

lemma veil_energy :
    (veil d h).negPoint.energy = log (Nat.card M) := by
  have : 0 < Nat.card Y := Nat.card_pos
  have : 0 < Nat.card M := Nat.card_pos
  have : 0 < Nat.card (I → M) := Nat.card_pos
  have f := Partn.count_eq (p := (veil d h).part) rfl (key_equip d h).surjective
  rw [Reading.energy_negPoint, Partn.mass, f, Deck, Nat.card_prod, Nat.card_prod,
    Nat.card_prod, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, log_mul, log_mul, log_mul]
  · ring
  all_goals positivity

variable {X : Type} [MetricSpace X] [Zero X] [CAT0Cone X]
variable (B : Book (Deck Y I M) X)

lemma chorus_start :
    pairing (B (veil d 0).negPoint) (B chorus.point) = 0 := by
  refine B.pairing_neg_of_le (fun x y eq => ?_)
  refine ⟨trivial,trivial, ?_⟩
  change x.2.2 = y.2.2
  simpa [key] using congrArg Prod.snd ((veil_same ..).mp eq)

lemma solo_add (i : I) (σ : Equiv.Perm M) :
    coneAdd (B (veil d (solo i σ)).negPoint) (B chorus.point) = B (omitted i).point := by
  classical
  let f := key d (solo i σ)
  let g : Deck Y I M → M := fun w => w.2.2 i
  have inject : Function.Injective (fun w => (f w, g w)) := by
    intro x y he
    obtain ⟨e,t⟩ := Prod.mk.inj he
    have m := congrFun (congrArg Prod.snd e) i
    simp only [f,key,Pi.sub_apply,solo, ite_eq_left] at m
    unfold g at t
    rw [t] at m
    exact (mix d (solo i σ)).injective (Prod.ext e (σ.injective (sub_right_injective m)))
  have surj : Function.Surjective (fun w => (f w, g w)) := by
    let := Fintype.ofFinite Y
    let := Fintype.ofFinite M
    exact ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨inject,Fintype.card_congr (mix d (solo i σ))⟩).2
  have eq := Equip.of_bijective (f := fun w => (f w, g w)) ⟨inject, surj⟩
  let r := veil d (solo i σ)
  let s := eq.right.read
  have hi : r.Indep s := Reading.Indep.of_equip eq le_rfl le_rfl
  have top : hi.joint = ⊤ := by
    ext x y
    rw [hi.joint_part, Partn.same_sup]
    change _ ↔ x = y
    exact ⟨fun h => inject (Prod.ext h.1 h.2), by rintro rfl; exact ⟨rfl,rfl⟩⟩
  have same (x y : Deck Y I M) :
      (omitted i).part.same x y ↔ ∀ j ≠ i, x.2.2 j = y.2.2 j := by
    simp [omitted, Page.same_part]
  have le : omitted i ≤ r := by
    intro x y h
    apply (same ..).mpr
    intro j ne
    simpa [key, solo, ne] using congrFun (congrArg Prod.snd ((veil_same ..).mp h)) j
  have p : (hi.symm.mono le_rfl le).joint = chorus := by
    ext x y
    rw [Reading.Indep.joint_part, Partn.same_sup, same]
    simp only [chorus, Reading.part_prod, Partn.same_prod, Reading.part_bot,
      Partn.same_bot, Reading.part_top, Partn.same_top, true_and]
    change (x.2.2 i = y.2.2 i ∧ _) ↔ _
    exact ⟨fun h => funext fun j => if e : j = i then e.symm ▸ h.1 else h.2 j e, by
      intro he; simp [he]⟩
  rw [← p]
  exact B.negAdd_cancel hi top le

omit [AddCommGroup Y] [AddCommGroup M] in
lemma chorus_sum [Nonempty I] (x : X) :
    ∑ i : I, pairing (B (omitted i).point) x ≤
      ((Fintype.card I:ℝ) - 1) * pairing (B chorus.point) x := by
  classical
  let p : Page (I → M) I := ⟨_, Equiv.refl _⟩
  let image v := B.right.right (p.point v)
  let s (i : I) := ({i}ᶜ : Set I).indicator (1 : I → ℝ)
  have card : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  have point i : image (s i) = B (omitted i).point := by
    simp [image, s, Page.point_indicator, Book.right_apply, omitted, Reading.point_prod, p]
  have full : image 1 = B chorus.point := by
    simp [image, Book.right_apply, chorus, Reading.point_prod]
  have step (a : Finset I) :
      ∑ i ∈ a, pairing (B (omitted i).point) x ≤ pairing (image (a.sum s)) x := by
    induction a using Finset.induction_on with
    | empty => simp [image]
    | @insert i a hi ha =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← point]
      unfold image
      rw [Book.map_point_add]
      exact (add_le_add le_rfl ha).trans (pairing_coneAdd_ge ..)
  have key := step Finset.univ
  have e : ∑ i, s i = ((Fintype.card I:ℝ)-1) • (1 : I → ℝ) := by
    ext j
    have q i : s i j = 1 - (if i = j then (1:ℝ) else 0) := by
      by_cases h : i = j
      · subst i; simp [s]
      · simp [s, h, Ne.symm h]
    simp [Finset.sum_apply,q,Finset.sum_sub_distrib]
  rw [e] at key
  unfold image at key
  rw [Book.map_point_smul _ _ _ (by linarith), pairing_dilate _ _ (by linarith)] at key
  rwa [← full]

lemma chorus_energy :
    (chorus (Y := Y) (I := I) (M := M)).point.energy = Fintype.card I * log (Nat.card M) := by
  unfold chorus
  rw [Reading.point_prod, Reading.point_prod, BookPoint.energy_prod, BookPoint.energy_prod,
    Reading.energy_point (⊤ : Reading (I → M)), Partn.mass, Reading.part_top, Partn.count_top,
    Nat.card_fun, Nat.cast_pow, log_pow]
  simp

def wrap (p : Reading Y) : Reading (Deck Y I M) := p.prod ⊥

def hole (p : Reading Y) : Reading (Deck Y I M) := p.prod (Reading.prod ⊤ ⊥)

variable (p : Reading Y)

omit [AddCommGroup Y] [AddCommGroup M] [CAT0Cone X] in
lemma wrap_book :
    B (wrap p).point = B.left p.point := by
  rw [wrap, Reading.point_prod, Reading.point_bot, Book.left_apply]

lemma hole_energy :
    (hole (M := M) (I := I) p).point.energy = p.point.energy + log (Nat.card M) := by
  rw [hole, Reading.point_prod, Reading.point_prod, BookPoint.energy_prod, BookPoint.energy_prod,
    Reading.energy_point (⊤ : Reading M), Partn.mass, Reading.part_top, Partn.count_top]
  simp

lemma balance :
    coneAdd (B (wrap ⊤).point)
      (coneAdd (coneAdd (B (hole p).point) (B (BookPoint.const (-1)))) (B chorus.point)) =
    B (wrap p).point := by
  have e : (hole (M := M) (I := I) p).Indep chorus :=
    Reading.Indep.of_equip (f := fun w => (w.1,w.2.1)) (g := fun w => w.2.2)
      (Equip.equiv (Equiv.prodAssoc ..).symm)
      (by
        rw [Partn.le_def]
        intro x y h
        obtain ⟨a,b⟩ := Prod.mk.inj h
        simp [hole, a,b])
      (by intro x y h; exact ⟨trivial,trivial,h⟩)
  have eq : e.joint = p.prod ⊤ := by
    ext
    rw [e.joint_part, Partn.same_sup]
    simp [hole, chorus, Prod.ext_iff, and_assoc]
  rw [← Book.map_shift, ← Reading.negPoint, Book.negAdd_joint _ e, eq, Reading.negPoint_prod,
    Reading.negPoint_top, ← Book.left_apply, wrap_book, Reading.point_top, coneAdd_comm,
    Book.neg_add_full, wrap_book]

end
end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
