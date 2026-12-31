module

public import OAI.NumberTheory.Langlands.PagesDefs

/-!
# Basic API for partitions and balanced partitions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

variable {Ω Ω' : Type} {x y z : Ω}

namespace Partn

variable {p q : Partn Ω}

theorem le_def : p ≤ q ↔ ∀ ⦃x y⦄, q.same x y → p.same x y := Iff.rfl

theorem same.mono (h : q.same x y) (hp : p ≤ q) : p.same x y := le_def.mp hp h

@[ext]
theorem ext (h : ∀ x y, p.same x y ↔ q.same x y) : p = q :=
  le_antisymm (le_def.mpr fun _ _ => (h _ _).mpr) (le_def.mpr fun _ _ => (h _ _).mp)

@[refl, simp] theorem refl (p : Partn Ω) (x) : p.same x x := p.setoid.refl' _

@[symm] theorem same.symm (h : p.same x y) : p.same y x := p.setoid.symm' h

theorem same.trans (h : p.same x y) (k : p.same y z) : p.same x z := p.setoid.trans' h k

theorem same_comm : p.same x y ↔ p.same y x := ⟨same.symm, same.symm⟩

@[simp] theorem same_top : (⊤ : Partn Ω).same x y ↔ x = y := Iff.rfl

@[simp] theorem same_bot : (⊥ : Partn Ω).same x y := trivial

@[simp] theorem same_sup : (p ⊔ q).same x y ↔ p.same x y ∧ q.same x y := Iff.rfl

@[simp] theorem same_sSup {s : Set (Partn Ω)} :
    (sSup s).same x y ↔ ∀ r ∈ s, r.same x y := Iff.rfl

@[simp] theorem same_iSup {ι : Sort*} {r : ι → Partn Ω} :
    (⨆ i, r i).same x y ↔ ∀ i, (r i).same x y := by
  change (sSup (Set.range r)).same x y ↔ _
  rw [same_sSup, Set.forall_mem_range]

@[simp] theorem same_ofFun {α : Type*} {f : Ω → α} : (ofFun f).same x y ↔ f x = f y := Iff.rfl

@[simp] theorem same_comap {p : Partn Ω'} {f : Ω → Ω'} :
    (p.comap f).same x y ↔ p.same (f x) (f y) := Iff.rfl

theorem label_surjective (p : Partn Ω) : Function.Surjective p.label :=
  Quotient.mk_surjective

@[simp] theorem label_eq : p.label x = p.label y ↔ p.same x y :=
  ⟨Quotient.exact, Quotient.sound⟩

@[simp] theorem ofFun_label (p : Partn Ω) : ofFun p.label = p := by ext; simp

@[simp] theorem mem_cell : y ∈ p.cell x ↔ p.same x y := Iff.rfl

@[simp] theorem mem_fiber (i : p.Label) : x ∈ p.fiber i ↔ p.label x = i := Iff.rfl

@[simp] theorem fiber_label : p.fiber (p.label x) = p.cell x := by
  ext
  rw [mem_fiber, label_eq, same_comm, mem_cell]

theorem fiber_nonempty (p : Partn Ω) (i : p.Label) : (p.fiber i).Nonempty := p.label_surjective _

section
variable {α : Type*} {f : Ω → α}

/-- Factor through a partition's labels. -/
def descend (f : Ω → α) (hp : ofFun f ≤ p) : p.Label → α :=
  Quotient.lift f fun _ _ h => le_def.mp hp h

@[simp] theorem descend_label (hp : ofFun f ≤ p) : descend f hp (p.label x) = f x := rfl

theorem descend_surjective (hp : ofFun f ≤ p) (hf : Function.Surjective f) :
    Function.Surjective (descend f hp) := by
  intro a
  obtain ⟨x, rfl⟩ := hf a
  exact ⟨p.label x, rfl⟩

theorem descend_injective (hp : ofFun f = p) :
    Function.Injective (descend f hp.le) := by
  intro i j
  obtain ⟨x, rfl⟩ := p.label_surjective i
  obtain ⟨y, rfl⟩ := p.label_surjective j
  rw [descend_label, descend_label, label_eq]
  exact fun h => le_def.mp hp.ge h

/-- Relabel cells by values of a given function. -/
def labelEquiv (hp : ofFun f = p) (hf : Function.Surjective f) : p.Label ≃ α :=
  Equiv.ofBijective _ ⟨descend_injective hp, descend_surjective hp.le hf⟩

@[simp] theorem labelEquiv_label (hp : ofFun f = p) (hf : Function.Surjective f) :
    labelEquiv hp hf (p.label x) = f x := rfl

theorem count_eq (hp : ofFun f = p) (hf : Function.Surjective f) :
    p.count = Nat.card α := Nat.card_congr (labelEquiv hp hf)

end

section Card
variable [Finite Ω]

theorem count_mono : Monotone (count (Ω := Ω)) := by
  intro p q h
  exact Nat.card_le_card_of_surjective _ <|
    descend_surjective (by simpa only [ofFun_label] using h) p.label_surjective

theorem count_pos [Nonempty Ω] (p : Partn Ω) : 0 < p.count := by
  have : Nonempty p.Label := ⟨p.label (Classical.ofNonempty)⟩
  exact Nat.card_pos

theorem count_le_card (p : Partn Ω) : p.count ≤ Nat.card Ω :=
  Nat.card_le_card_of_surjective _ p.label_surjective

theorem mass_mono [Nonempty Ω] : Monotone (mass (Ω := Ω)) := by
  intro p q h
  exact Real.log_le_log (by exact_mod_cast p.count_pos) (by exact_mod_cast count_mono h)

theorem mass_nonneg [Nonempty Ω] (p : Partn Ω) : 0 ≤ p.mass :=
  Real.log_nonneg (by exact_mod_cast p.count_pos)

end Card

@[simp] theorem count_top : (⊤ : Partn Ω).count = Nat.card Ω :=
  count_eq (f := id) (by ext; simp) Function.surjective_id

@[simp] theorem count_bot [Nonempty Ω] : (⊥ : Partn Ω).count = 1 :=
  (count_eq (f := fun _ => ()) (by ext; simp) (fun _ => ⟨Classical.ofNonempty, rfl⟩)).trans
    (by simp)

@[simp] theorem cell_bot : (⊥ : Partn Ω).cell x = Set.univ := by ext; simp

@[simp] theorem cell_top : (⊤ : Partn Ω).cell x = {x} := by ext; simp [eq_comm]

theorem balanced_bot : (⊥ : Partn Ω).Balanced := fun _ _ => by simp

theorem balanced_top : (⊤ : Partn Ω).Balanced := fun _ _ => by simp

section split

/-- If all fibers have the same size, enumerate so each fiber corresponds to the same
positions. -/
def splitOfCard [Finite Ω] {n : ℕ} (hn : ∀ i, (p.fiber i).ncard = n) :
    Ω ≃ p.Label × Fin n :=
  (Equiv.sigmaFiberEquiv p.label).symm.trans
    ((Equiv.sigmaCongrRight fun i =>
        Finite.equivFinOfCardEq ((Nat.card_coe_set_eq _).trans (hn i))).trans
      (Equiv.sigmaEquivProd _ _))

@[simp] theorem splitOfCard_fst [Finite Ω] {n : ℕ} (hn : ∀ i, (p.fiber i).ncard = n) :
    (splitOfCard hn x).1 = p.label x := rfl

theorem Balanced.cell_eq [Finite Ω] (h : p.Balanced) (x : Ω) :
    (p.cell x).ncard = p.size := by
  have h' : ∀ i, (p.fiber i).ncard = (p.cell x).ncard := by
    intro i
    obtain ⟨y, rfl⟩ := p.label_surjective i
    rw [fiber_label]
    exact h y x
  have : Nonempty Ω := ⟨x⟩
  rw [size, Nat.card_congr (splitOfCard h'), Nat.card_prod, Nat.card_fin]
  exact (Nat.mul_div_cancel_left _ p.count_pos).symm

theorem Balanced.fiber_eq [Finite Ω] (h : p.Balanced) (i) : (p.fiber i).ncard = p.size := by
  obtain ⟨x, rfl⟩ := p.label_surjective i
  rw [fiber_label, h.cell_eq]

theorem Balanced.count_mul_size [Finite Ω] (h : p.Balanced) :
    p.count * p.size = Nat.card Ω := by
  rw [Nat.card_congr (splitOfCard h.fiber_eq), Nat.card_prod, Nat.card_fin]
  rfl

theorem Balanced.size_pos [Finite Ω] [Nonempty Ω] (h : p.Balanced) : 0 < p.size := by
  have : 0 < p.count * p.size := h.count_mul_size ▸ Nat.card_pos
  exact Nat.pos_of_mul_pos_left this

end split

theorem count_comap {p : Partn Ω} {f : Ω' → Ω} (hf : Function.Surjective f) :
    (p.comap f).count = p.count :=
  count_eq (p := p.comap f) (by ext; simp) (p.label_surjective.comp hf)

theorem ncard_cell_comap_equiv (p : Partn Ω) (e : Ω' ≃ Ω) (x : Ω') :
    ((p.comap e).cell x).ncard = (p.cell (e x)).ncard :=
  by
    apply Set.ncard_congr (fun y _ => e y) (by simp) (by simp)
    intro b hb
    obtain ⟨b, rfl⟩ := e.surjective b
    exact ⟨b, hb, rfl⟩

theorem Balanced.comap_equiv (h : p.Balanced) (e : Ω' ≃ Ω) : (p.comap e).Balanced := by
  intro x y
  rw [ncard_cell_comap_equiv, ncard_cell_comap_equiv]
  exact h _ _

/- Principle for proving balance and cell cardinalities by exhibiting a product
decomposition of the alphabet. -/
section prod
variable {α β : Type*} (e : Ω ≃ α × β)

theorem cell_eq_of_equiv (he : ∀ x y, p.same x y ↔ (e x).1 = (e y).1) (x) :
    (p.cell x).ncard = Nat.card β := by
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective (fun y => (e y.val).2) ⟨?_, ?_⟩)
  · intro y z h
    exact Subtype.ext (e.injective (Prod.ext
      (((he _ _).mp y.property).symm.trans ((he _ _).mp z.property)) h))
  · intro b
    obtain ⟨y, hy⟩ := e.surjective ((e x).1, b)
    exact ⟨⟨y, (he _ _).mpr (congrArg Prod.fst hy).symm⟩, congrArg Prod.snd hy⟩

theorem balanced_of_equiv (he : ∀ x y, p.same x y ↔ (e x).1 = (e y).1) :
    p.Balanced := fun _ _ => by rw [cell_eq_of_equiv e he, cell_eq_of_equiv e he]

end prod

end Partn

namespace Reading

instance : BoundedOrder (Reading Ω) where
  bot := ⟨⊥, Partn.balanced_bot⟩
  top := ⟨⊤, Partn.balanced_top⟩
  bot_le r := (bot_le : ⊥ ≤ r.part)
  le_top r := (le_top : r.part ≤ ⊤)

@[simp] theorem part_top : (⊤ : Reading Ω).part = ⊤ := rfl
@[simp] theorem part_bot : (⊥ : Reading Ω).part = ⊥ := rfl

theorem le_def {r s : Reading Ω} : r ≤ s ↔ r.part ≤ s.part := Iff.rfl

/-- Split as cell labels × index within cells. -/
def split [Finite Ω] (r : Reading Ω) : Ω ≃ r.part.Label × Fin r.part.size :=
  Partn.splitOfCard r.balanced.fiber_eq

@[simp] theorem split_fst [Finite Ω] (r : Reading Ω) (x : Ω) :
    (r.split x).1 = r.part.label x := rfl

def comap (r : Reading Ω) (e : Ω' ≃ Ω) : Reading Ω' :=
  ⟨_, r.balanced.comap_equiv e⟩

@[simp] theorem part_comap (r : Reading Ω) (e : Ω' ≃ Ω) :
    (r.comap e).part = r.part.comap e := rfl

/-- Reveal one factor in a product encoding. -/
def ofProd {α β : Type*} (e : Ω ≃ α × β) : Reading Ω where
  part := Partn.ofFun (fun x => (e x).1)
  balanced := Partn.balanced_of_equiv e (fun _ _ => Iff.rfl)

@[simp] theorem part_ofProd {α β : Type*} (e : Ω ≃ α × β) :
    (ofProd e).part = Partn.ofFun (fun x => (e x).1) := rfl

end Reading
end OAI.NumberTheory.Langlands
