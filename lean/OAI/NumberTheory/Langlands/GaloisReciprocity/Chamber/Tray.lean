module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Chip
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Quotient.Card

/-!
# Row module readout on one tray
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

namespace Tray

section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Finite X] [Finite Y]

/-- Writing by translations in a chosen section. -/
def setter (g : X → Y) (l : Y → X) (h : ∀ x y, g (x + l y) = g x + y) :
    Port (Lab.ofFinite Y) (Lab.ofFinite X) :=
  let p := fun (x : X) y => (x - l (g x)) + l y
  have e (x : X) (y) : g (p x y) = y := by
    have z := h (x - l (g x)) (g x)
    rw [sub_add_cancel] at z
    have z' : g (x - l (g x)) = 0 :=
      add_right_cancel (z.symm.trans (zero_add _).symm)
    dsimp [p]
    rw [h, z', zero_add]
  { get := g
    put := p
    get_put := e
    put_get := fun _ => sub_add_cancel ..
    put_put := fun x y z => by
      change (p x y - l (g (p x y))) + l z = p x z
      rw [e]
      simp [p] }
end

variable {R ι : Type} [CommRing R]
local notation "D" => ι → R
local notation "RowSeg" => Submodule R (ι → R)

/-- Rows supported on a coordinate block. -/
def zone (s : Set ι) : RowSeg where
  carrier := {v | ∀ j ∉ s, v j = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb j hj := by rw [Pi.add_apply, ha j hj, hb j hj, add_zero]
  smul_mem' c _ ha j hj := by rw [Pi.smul_apply, ha j hj, smul_zero]

lemma zone_mono {s t : Set ι} (h : s ⊆ t) : zone (R:=R) s ≤ zone t :=
  fun _ ha j hj => ha j (fun hz => hj (h hz))

def area (A : RowSeg) : Set ι := {j | ∃ x ∈ A, x j ≠ 0}

lemma area_subset {A : RowSeg} {s} : area A ⊆ s ↔ A ≤ zone s :=
  ⟨fun h _ hx _ hj => by_contra fun h' => hj (h ⟨_,hx,h'⟩),
   fun h _ ⟨_,hx,h'⟩ => by_contra fun hj => h' (h hx _ hj)⟩

variable [Fintype ι]

lemma dot_eq {s : Set ι} {v x y : D} (hv : v ∈ zone s)
    (h : ∀ j ∈ s, x j = y j) : v ⬝ᵥ x = v ⬝ᵥ y := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ s
  · rw [h j hj]
  · rw [hv j hj, zero_mul, zero_mul]

/-- Tray readout alphabet: quotient by annihilator. -/
abbrev QuotRow (A : RowSeg) := (D) ⧸ orth A

def read (A : RowSeg) : (D) →ₗ[R] QuotRow A := (orth A).mkQ

lemma read_eq (A : RowSeg) {x y} : read A x = read A y ↔ x-y ∈ orth A :=
  Submodule.Quotient.eq _

lemma read_iff (A : RowSeg) {x y} :
    read A x = read A y ↔ ∀ v ∈ A, v ⬝ᵥ x = v ⬝ᵥ y := by
  simp only [read_eq, mem_orth, dotProduct_sub, sub_eq_zero]

lemma read_mono {A B : RowSeg} (h : A ≤ B) {x y} (e : read B x = read B y) :
    read A x = read A y :=
  (read_iff A).mpr fun _ hv => (read_iff B).mp e _ (h hv)

lemma read_zone {A : RowSeg} {s} (h : A ≤ zone s) {x y} (e : ∀ j ∈ s, x j = y j) :
    read A x = read A y :=
  (read_iff A).mpr fun _ hv => dot_eq (h hv) e

lemma read_sup (A B : RowSeg) {x y} :
    read (A ⊔ B) x = read (A ⊔ B) y ↔ read A x = read A y ∧ read B x = read B y := by
  refine ⟨fun h => ⟨read_mono le_sup_left h, read_mono le_sup_right h⟩, ?_⟩
  simp only [read_iff]
  rintro ⟨ha,hb⟩ v hv
  obtain ⟨a,ha',b,hb',rfl⟩ := Submodule.mem_sup.mp hv
  rw [add_dotProduct, add_dotProduct, ha a ha', hb b hb']

lemma read_span (v : D) {x y} :
    read (Submodule.span R {v}) x = read (Submodule.span R {v}) y ↔
      v ⬝ᵥ x = v ⬝ᵥ y := by
  rw [read_iff]
  refine ⟨fun h => h v (Submodule.subset_span rfl), fun h w hw => ?_⟩
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [smul_dotProduct, smul_dotProduct, h]

lemma read_zone_iff (s : Set ι) {x y : D} :
    read (zone (R:=R) s) x = read (zone (R:=R) s) y ↔ ∀ j ∈ s, x j = y j := by
  classical
  refine ⟨fun h j hj => ?_, read_zone le_rfl⟩
  have hv : (Pi.single j (1:R) : D) ∈ zone s :=
    fun _ hi => Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj hi).symm _
  simpa using (read_iff _).mp h _ hv

lemma exists_draw (A : RowSeg) (y : QuotRow A) :
    ∃ x ∈ zone (area A), read A x = y := by
  classical
  obtain ⟨x,rfl⟩ := (orth A).mkQ_surjective y
  refine ⟨(fun j => if j ∈ area A then x j else 0), fun _ hj => ite_eq_right hj,
    read_zone (area_subset.mp le_rfl) (fun _ hj => ite_eq_left hj)⟩

def draw (A : RowSeg) (y : QuotRow A) : D := (exists_draw A y).choose

lemma read_draw (A : RowSeg) (y) : read A (draw A y) = y := (exists_draw A y).choose_spec.2

lemma draw_zone {A : RowSeg} {s} (h : A ≤ zone s) (y) : draw A y ∈ zone s :=
  zone_mono (area_subset.mpr h) (exists_draw A y).choose_spec.1

variable [Finite R]

instance (A : RowSeg) : Finite (QuotRow A) :=
  Finite.of_surjective _ (orth A).mkQ_surjective

def port (A : RowSeg) : Port (Lab.ofFinite (QuotRow A)) (Tray R ι) :=
  setter (read A) (draw A) (fun _ _ => by rw [map_add, read_draw])

lemma inside {A : RowSeg} {s} (h : A ≤ zone s) : (port A).Inside s := by
  have put (x y j) :
      (port A).put x y j = x j - draw A (read A x) j + draw A y j := rfl
  apply Port.inside_of_put
  · intro x y j hj
    rw [put, draw_zone h _ j hj, draw_zone h _ j hj, sub_zero, add_zero]
  intro x x' e y j hj
  rw [put, put, read_zone h e, e j hj]

lemma quot_card (h : DualOK R) (A : RowSeg) : Nat.card (QuotRow A) = Nat.card A :=
  Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := orth A))
    ((mul_comm ..).trans ((orth A).card_eq_card_quotient_mul_card.symm.trans (h.card A).symm))

/-! ## Splitting off the meet

Given row modules A,B, we remove from A's reading the part coming from the
meet. This residual reading can be written by a section annihilating B.
-/

variable (d : DualOK R) (A B : Submodule R (ι → R))

def extra : Submodule R (QuotRow A) :=
  (orth B).map (read A)

def residue (x : D) : QuotRow A :=
  read A x - read A (draw (A ⊓ B) (read (A ⊓ B) x))

include d in
lemma residue_mem (x) : residue A B x ∈ extra A B := by
  have e : orth (A ⊓ B) = orth A ⊔ orth B := d.dual.map_inf A B
  let y := draw (A ⊓ B) (read (A ⊓ B) x)
  have h : x-y ∈ orth (A ⊓ B) := (read_eq _).mp (read_draw _ _).symm
  rw [e] at h
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp h
  have z : read A u = 0 := by rw [← map_zero (read A), read_eq, sub_zero]; exact hu
  exact ⟨v,hv,show read A v = read A x - read A y by
    rw [← map_sub, ← he, map_add, z, zero_add]⟩

omit [Finite R] in
lemma residue_eq {x y} (h : read (A ⊓ B) x = read (A ⊓ B) y) :
    residue A B x = residue A B y ↔ read A x = read A y := by
  simp only [residue, h, sub_left_inj]

include d in
lemma exists_residual :
    ∃ (Y : Alphabet) (p : Port Y (Tray R ι)),
      (port B).Off p ∧ (port (A ⊓ B)).Off p ∧
      (∀ x y, read A x = read A y ↔
        read (A ⊓ B) x = read (A ⊓ B) y ∧ p.get x = p.get y) ∧
      (∀ x y, read (A ⊔ B) x = read (A ⊔ B) y ↔
        read B x = read B y ∧ p.get x = p.get y) := by
  choose l hl el using show ∀ t : extra A B, ∃ z ∈ orth B, read A z = t from fun t => t.2
  let g (x) : extra A B := ⟨_, residue_mem d A B x⟩
  have zero (t) : read B (l t) = 0 := by
    rw [← map_zero (read B), read_eq, sub_zero]
    exact hl t
  have law (x) (t) : g (x + l t) = g x + t := by
    have e : read (A ⊓ B) (x + l t) = read (A ⊓ B) x :=
      read_mono inf_le_right (by rw [map_add, zero, add_zero])
    apply Subtype.ext
    change residue A B (x + l t) = residue A B x + t
    rw [residue, e, map_add, el, add_sub_right_comm, residue]
  let p := setter g l law
  have off (x y) : read B (p.put x y) = read B x := by
    change read B (x - l (g x) + l y) = read B x
    rw [map_add, map_sub, zero, zero, sub_zero, add_zero]
  have eq {x y} (h : read (A ⊓ B) x = read (A ⊓ B) y) :
      p.get x = p.get y ↔ read A x = read A y :=
    (show g x = g y ↔ _ from Subtype.ext_iff.trans (residue_eq A B h))
  refine ⟨_, p, off, fun _ _ => read_mono inf_le_right (off ..), ?_, ?_⟩
  · intro x y
    refine ⟨fun h => ?_, fun ⟨e,h⟩ => (eq e).mp h⟩
    have e := read_mono (inf_le_left (b:=B)) h
    exact ⟨e,(eq e).mpr h⟩
  intro x y
  rw [read_sup, and_comm]
  exact and_congr_right (fun h => (eq (read_mono inf_le_right h)).symm)

end Tray

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
