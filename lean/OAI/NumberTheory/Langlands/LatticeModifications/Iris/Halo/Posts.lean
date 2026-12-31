module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Desk

/-!
# Lattice of patches

Working modulo negligible losses. Used only for the proof of visibility;
lifting to literal cuts essential in some steps that don't respect negligible
losses (especially multiplication).
-/

set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
open Filter
open scoped Ac Topology

variable {I : Type} {d : Desk I}

/-- Background hypotheses. -/
class Rich (X : Cord d) : Prop where
  clear : d.Open
  has : ∃ r, X.Weighs r

variable (X : Cord d) [Rich X]

include X in
theorem clear : d.Open := Rich.clear X

theorem up : X.Pos :=
  (Rich.has (X := X)).choose_spec.pos

omit [Rich X] in
theorem rich_of (hd : d.Open) {r} (h : X.Weighs r) : Rich X := ⟨hd,r,h⟩

section prices
variable {p q : I → ℝ}

abbrev price := d.price X.unit

theorem pricey (h : ∀ᶠ i in d.U.f, p i ≤ q i) : price X p ≤ price X q :=
  Bud.lot_mono (by
    filter_upwards [h, (clear X).pos, up X] with i hi hi' hi''
    exact div_le_div_of_nonneg_right hi (mul_pos hi' hi'').le)

omit [Rich X] in
theorem same_price (h : ∀ᶠ i in d.U.f, p i = q i) : price X p = price X q :=
  Bud.lot_congr (h.mono fun i hi => congrArg (· / (d.scale i * X.unit i)) hi)

omit [Rich X]

theorem price_zero : price X (fun _ => 0) = 0 := by
  unfold price Desk.price
  simp only [zero_div, Bud.lot_zero]

theorem price_add (p q) : price X p + price X q = price X (fun i => p i + q i) := by
  unfold price Desk.price
  simp only [add_div, Bud.lot_add]

theorem price_sub (p q) : price X p - price X q = price X (fun i => p i - q i) := by
  unfold price Desk.price
  simp only [sub_div, Bud.lot_sub]

theorem price_smul (k : ℝ) (p) : k • price X p = price X (fun i => k * p i) := by
  unfold price Desk.price
  simp only [mul_div_assoc, Bud.lot_smul]
end prices

section raw
variable (A B C D : X.Cut)

omit [Rich X] in
private theorem loss : X.loss A B = price X (fun i => gap (A i) (B i)) := rfl

theorem nonneg : 0 ≤ X.loss A B := by
  rw [←price_zero X]
  exact pricey X (.of_forall fun _ => gap_nonneg ..)

theorem triangle : X.loss A C ≤ X.loss A B + X.loss B C := by
  rw [loss, loss, loss, price_add]
  exact pricey X (.of_forall fun _ => gap_triangle ..)

theorem loss_lattice : X.loss (A ⊔ B) (C ⊔ D) + X.loss (A ⊓ B) (C ⊓ D) ≤ X.loss A C + X.loss B D := by
  simp only [loss, price_add]
  exact pricey X (.of_forall fun _ => gap_sup_add_gap_inf ..)

variable {A B C D}


omit [Rich X] in
theorem below (h : ∀ᶠ i in d.U.f, A i ≤ B i) : X.Below A B := by
  rw [Cord.Below, ←price_zero X]
  exact same_price X (h.mono fun _ hi => gap_eq_zero.mpr hi)

theorem lower (h : X.Below A B) : X.loss A C ≤ X.loss B C :=
  (triangle X A B C).trans_eq (by rw [h, zero_add])

theorem upper (h : X.Below A B) : X.loss C B ≤ X.loss C A :=
  (triangle X C A B).trans_eq (by rw [h, add_zero])

theorem below_trans (h : X.Below A B) (k : X.Below B C) : X.Below A C :=
  (nonneg X ..).antisymm' ((lower X h).trans k.le)

theorem loss_mono (h : X.Below A B) (k : X.Below C D) : X.loss A D ≤ X.loss B C :=
  (lower X h).trans (upper X k)

theorem below_sup (h : X.Below A C) (k : X.Below B D) : X.Below (A ⊔ B) (C ⊔ D) :=
  (nonneg X ..).antisymm' (calc
    _ ≤ _ := (le_add_of_nonneg_right (nonneg X ..)).trans (loss_lattice X A B C D)
    _ = 0 := by rw [h,k,add_zero])

theorem below_inf (h : X.Below A C) (k : X.Below B D) : X.Below (A ⊓ B) (C ⊓ D) :=
  (nonneg X ..).antisymm' (calc
    _ ≤ _ := (le_add_of_nonneg_left (nonneg X ..)).trans (loss_lattice X A B C D)
    _ = 0 := by rw [h,k,add_zero])
end raw


def nullEq : Setoid X.Cut where
  r := X.Close
  iseqv := {
    refl := fun _ =>
      let h := below X (A := ‹X.Cut›) (.of_forall fun _ => le_rfl)
      ⟨h,h⟩
    symm := fun h => ⟨h.2,h.1⟩
    trans := fun h k => ⟨below_trans X h.1 k.1, below_trans X k.2 h.2⟩
  }

def Patch := Quotient (nullEq X)

def post : X.Cut → Patch X := Quotient.mk _

theorem present : Function.Surjective (post X) := Quotient.mk_surjective

theorem post_eq {A B} : post X A = post X B ↔ X.Close A B := Quotient.eq

variable {X}

def toll : Patch X → Patch X → Bud d.U :=
  Quotient.lift₂ X.loss fun _ _ _ _ h k =>
    (loss_mono X h.1 k.2).antisymm (loss_mono X h.2 k.1)

@[simp] theorem posted (A B) : toll (post X A) (post X B) = X.loss A B := rfl

instance : PartialOrder (Patch X) where
  le a b := toll a b = 0
  le_refl a := by
    obtain ⟨A,rfl⟩ := present X a
    exact below X (.of_forall fun _ => le_rfl)
  le_trans a b c := by
    obtain ⟨A,rfl⟩ := present X a
    obtain ⟨B,rfl⟩ := present X b
    obtain ⟨C,rfl⟩ := present X c
    exact below_trans X
  le_antisymm a b := by
    obtain ⟨A,rfl⟩ := present X a
    obtain ⟨B,rfl⟩ := present X b
    exact fun h k => (post_eq X).mpr ⟨h,k⟩


theorem zero_toll {a b : Patch X} : toll a b = 0 ↔ a ≤ b := .rfl

variable (X)

theorem post_le {A B} : post X A ≤ post X B ↔ X.Below A B := .rfl

theorem post_mono : Monotone (post X) := fun _ _ h => below X (.of_forall h)

theorem post_same {A B} (h : ∀ᶠ i in d.U.f, A i = B i) : post X A = post X B :=
  le_antisymm (below X (h.mono fun _ hi => hi.le)) (below X (h.mono fun _ hi => hi.ge))

variable {X}

instance : Lattice (Patch X) where
  sup := Quotient.lift₂ (fun A B => post X (A ⊔ B)) fun _ _ _ _ h k =>
    (post_eq X).mpr ⟨below_sup X h.1 k.1, below_sup X h.2 k.2⟩
  inf := Quotient.lift₂ (fun A B => post X (A ⊓ B)) fun _ _ _ _ h k =>
    (post_eq X).mpr ⟨below_inf X h.1 k.1, below_inf X h.2 k.2⟩
  le_sup_left a b := by
    obtain ⟨A,rfl⟩ := present X a
    obtain ⟨B,rfl⟩ := present X b
    exact post_mono X le_sup_left
  le_sup_right a b := by
    obtain ⟨A,rfl⟩ := present X a
    obtain ⟨B,rfl⟩ := present X b
    exact post_mono X le_sup_right
  sup_le a b c := by
    obtain ⟨A,rfl⟩ := present X a
    obtain ⟨B,rfl⟩ := present X b
    obtain ⟨C,rfl⟩ := present X c
    rintro h k
    have := below_sup X h k
    rw [sup_idem] at this
    exact this
  inf_le_left a b := by
    obtain ⟨A,rfl⟩ := present X a
    obtain ⟨B,rfl⟩ := present X b
    exact post_mono X inf_le_left
  inf_le_right a b := by
    obtain ⟨A,rfl⟩ := present X a
    obtain ⟨B,rfl⟩ := present X b
    exact post_mono X inf_le_right
  le_inf a b c := by
    obtain ⟨A,rfl⟩ := present X a
    obtain ⟨B,rfl⟩ := present X b
    obtain ⟨C,rfl⟩ := present X c
    rintro h k
    have := below_inf X h k
    rw [inf_idem] at this
    exact this

instance : BoundedOrder (Patch X) where
  top := post X ⊤
  bot := post X ⊥
  le_top a := by obtain ⟨A,rfl⟩ := present X a; exact post_mono X le_top
  bot_le a := by obtain ⟨A,rfl⟩ := present X a; exact post_mono X bot_le

variable (X)

@[simp] theorem post_top : post X ⊤ = ⊤ := rfl
@[simp] theorem post_bot : post X ⊥ = ⊥ := rfl
@[simp] theorem post_sup (A B) : post X (A ⊔ B) = post X A ⊔ post X B := rfl
@[simp] theorem post_inf (A B) : post X (A ⊓ B) = post X A ⊓ post X B := rfl

variable {X}
variable (a b c z : Patch X)


theorem positive : 0 ≤ toll a b := by
  obtain ⟨A,rfl⟩ := present X a
  obtain ⟨B,rfl⟩ := present X b
  exact nonneg X ..

theorem tri : toll a c ≤ toll a b + toll b c := by
  obtain ⟨A,rfl⟩ := present X a
  obtain ⟨B,rfl⟩ := present X b
  obtain ⟨C,rfl⟩ := present X c
  exact triangle X ..

@[simp] theorem toll_self : toll a a = 0 := zero_toll.mpr le_rfl

theorem toll_inf : toll a b = toll ⊤ (a ⊓ b) - toll ⊤ a := by
  obtain ⟨A,rfl⟩ := present X a
  obtain ⟨B,rfl⟩ := present X b
  rw [←post_inf, ←post_top, posted, posted, posted, loss, loss, loss, price_sub]
  apply same_price
  exact .of_forall (by intro i; simp [gap])

theorem toll_sup : toll a b = toll ⊤ b - toll ⊤ (a ⊔ b) := by
  obtain ⟨A,rfl⟩ := present X a
  obtain ⟨B,rfl⟩ := present X b
  rw [←post_sup, ←post_top, posted, posted, posted, loss, loss, loss, price_sub]
  apply same_price
  exact .of_forall (by intro i; simp [gap_eq])

variable {a b c z}

theorem step (h : b ≤ a) : toll a b = toll ⊤ b - toll ⊤ a := by
  rw [toll_inf, inf_of_le_right h]

theorem stack (h : b ≤ a) (k : c ≤ b) : toll a b + toll b c = toll a c := by
  rw [step h, step k, step (k.trans h)]
  simp


theorem lower_toll (h : a ≤ b) (c) : toll a c ≤ toll b c :=
  (tri ..).trans_eq (by rw [zero_toll.mpr h, zero_add])

theorem upper_toll (h : a ≤ b) (c) : toll c b ≤ toll c a :=
  (tri c a b).trans_eq (by rw [zero_toll.mpr h, add_zero])

@[gcongr] theorem both (h : a ≤ b) (k : c ≤ z) : toll a z ≤ toll b c :=
  (lower_toll h _).trans (upper_toll k _)

variable (a b c)

theorem via_inf : toll a (a ⊓ b) = toll a b := by rw [step inf_le_left, ←toll_inf]

theorem via_sup : toll (a ⊔ b) b = toll a b := by rw [step le_sup_right, ←toll_sup]

theorem split_inf : toll a (b ⊓ c) = toll a b + toll (a ⊓ b) c := by
  rw [←via_inf, ←via_inf a b, ←via_inf (a ⊓ b), ←inf_assoc, stack inf_le_left inf_le_left]

theorem split_sup : toll (a ⊔ b) c = toll a (b ⊔ c) + toll b c := by
  rw [←via_sup, ←via_sup b c, ←via_sup a, sup_assoc, stack le_sup_right le_sup_right]

instance : IsModularLattice (Patch X) := by
  -- lattice polynomial identity
  constructor
  rintro x y z h
  obtain ⟨A,rfl⟩ := present X x
  obtain ⟨B,rfl⟩ := present X y
  obtain ⟨C,rfl⟩ := present X z
  have h' : post X (A ⊔ C) = post X C := sup_eq_right.mpr h
  rw [←h', ←post_sup, ←post_inf, ←post_inf, ←post_sup]
  exact post_mono X (fun i => IsModularLattice.sup_inf_le_assoc_of_le _ le_sup_left)

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
