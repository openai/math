module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shelf
public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Sunbeam

/-!
# The response of a rank-one block to an ink shear
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin

open Matrix Digit Fr

variable {ι : Type} {n : ℕ} {E B R : Type} [CommRing R]

def camera (d : Bool) : Gauge n E R →* Gauge n E R :=
  if d then MonoidHom.pi (fun e => MGL.contragredient.toMonoidHom.comp
    (Pi.evalMonoidHom _ e))
  else .id _

structure Projector (ι : Type) (n : ℕ) (E B : Type) extends Shelf ι n E B where
  s : Step n E
  lane : B

namespace Projector

variable (L : Projector ι n E B)

def slot := L.strip L.lane L.s.factor

def pivot : Fin n := ⟨0,L.s.rank_pos.trans_le L.s.rank_le⟩

def axis (k : L.s.UpperIdx) : Fin n := if L.s.down then k.2 else k.1

lemma ports (hr : L.s.rank = 1) (k : L.s.UpperIdx) :
    (L.pivot = if L.s.down then k.1.val else k.2.val) ∧
    L.slot L.pivot ≠ L.slot (L.axis k) := by
  rw [Ne, L.slot.injective.eq_iff]
  have h := k.1.property
  have g := k.2.property
  cases d : L.s.down <;> simp [Fin.ext_iff,axis,pivot,d,Step.High,hr] at * <;> omega

lemma response (hr : L.s.rank = 1) (a : L.s.UpperIdx → R) (e) (i j : Fin n)
    (h : L.strip L.lane e j ≠ L.slot L.pivot ∨ i = j) :
    (camera L.s.down (L.s.upper a) e).val i j = if i = j then 1 else 0 := by
  have hn : ¬(i ≠ j ∧ e = L.s.factor ∧ j.val < L.s.rank) := by
    rintro ⟨hne,rfl,hj⟩
    have : j = L.pivot := Fin.ext (by change _ = 0; omega)
    exact (h.resolve_right hne) (by rw [this]; rfl)
  cases d : L.s.down
  · change (1 + L.s.off a) e i j = _
    rw [Pi.add_apply,Matrix.add_apply,Step.off, of_apply,dite_eq_right]
    · simp [one_apply]
    · rintro ⟨h₁,h₂⟩
      refine hn ⟨fun he => h₂ (he ▸ h₁), ?_⟩
      simpa [Step.High,d] using h₂
  · change (1 + L.s.off (-a)) e j i = _
    rw [Pi.add_apply, Matrix.add_apply,Step.off, of_apply,dite_eq_right]
    · simp [one_apply,eq_comm]
    · rintro ⟨h₁,h₂⟩
      refine hn ⟨fun he => h₂ (he.symm ▸ h₁), ?_⟩
      simpa [Step.High,d] using h₁


variable [DecidableEq ι]

lemma open_seam (hr : L.s.rank = 1) (z : Rˣ) (e) (i j) :
    (camera L.s.down (L.s.diag z) e).val i j =
    if i = j then if L.slot L.pivot = L.strip L.lane e i then (z⁻¹).val else 1 else 0 := by
  have hp : (L.slot L.pivot = L.strip L.lane e i) ↔ (e = L.s.factor ∧ i.val < L.s.rank) := by
    change (L.col (L.lane,L.s.factor,L.pivot) = L.col (L.lane,e,i)) ↔ _
    rw [L.col.injective.eq_iff]
    simp [pivot,Fin.ext_iff,hr,eq_comm]

  rw [Step.diag]
  cases d : L.s.down
  · change L.s.rev.shrink (z⁻¹).val e i j = _
    rw [Step.shrink, diagonal_apply]
    split
    · exact if_congr (by simpa [Step.High,d] using hp.symm) rfl rfl
    · rfl
  · change L.s.shrink (z⁻¹).val e j i = _
    rw [Step.shrink, diagonal_apply]
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl]
      exact if_congr (by simpa [Step.High,d] using hp.symm) rfl rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

variable [Fintype ι] [DecidableEq B]

def showBoth (x y : Gauge n E R) : GL ι R :=
  L.fill fun b => if b = L.lane then camera L.s.down y else camera (!L.s.down) x

lemma both_mul (w x y z : Gauge n E R) :
    L.showBoth (w * x) (y * z) = L.showBoth w y * L.showBoth x z := by
  unfold showBoth
  rw [← map_mul]
  congr 1
  funext b
  simp only [Pi.mul_apply]
  split <;> exact map_mul ..

lemma both_map {S : Type} [CommRing S] (g : R →+* S) (x y : Gauge n E R) :
    GeneralLinearGroup.map g (L.showBoth x y) =
      L.showBoth (Gauge.map g x) (Gauge.map g y) := by
  have cam (d) (u : Gauge n E R) :
      Gauge.map g (camera d u) = camera d (Gauge.map g u) := by
    cases d <;> rfl
  unfold showBoth
  rw [Shelf.map_fill]
  congr 1; funext b; split <;> exact cam ..

lemma message (hr : L.s.rank = 1) (a : L.s.UpperIdx → R)
    (i j : ι) (h : j ≠ L.slot L.pivot ∨ i = j) :
    (L.showBoth 1 (L.s.upper a)).val i j = if i = j then 1 else 0 := by
  unfold showBoth
  induction i,j using L.entry_induction
  case diag b e i j =>
    rw [Shelf.fill_diag]
    simp only [EmbeddingLike.apply_eq_iff_eq] at *
    split
    · subst b; exact L.response hr a _ _ _ h
    · simp [one_apply]
  case other he =>
    rw [Shelf.fill_other _ _ he, ite_eq_right (fun g => he ⟨_, g⟩)]
  case row he => exact L.fill_row _ he _


lemma axial (hr : L.s.rank = 1) (a : L.s.UpperIdx → R) (k : L.s.UpperIdx) :
    (L.showBoth 1 (L.s.upper a)).val (L.slot (L.axis k)) (L.slot L.pivot) =
    if L.s.down then -a k else a k := by
  rw [showBoth, slot, Shelf.fill_diag, ite_eq_left rfl, (L.ports hr k).1, axis]
  cases d : L.s.down
  · exact L.s.upper_entry a k
  · exact L.s.upper_entry (-a) k

lemma both_iris {p : Nat.Primes} (hr : L.s.rank = 1) (z : (FrameC p)ˣ) :
    L.showBoth 1 (L.s.diag z) = iris (L.slot L.pivot) z := by
  ext i j
  change (L.showBoth _ _).val i j =
    Matrix.diagonal (fun i => (if L.slot L.pivot = i then z⁻¹ else 1).val) i j
  rw [diagonal_apply, showBoth]
  induction i,j using L.entry_induction
  case diag b e i j =>
    rw [Shelf.fill_diag]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    split
    · subst b
      rw [L.open_seam hr]
      split_ifs <;> rfl
    · rename_i hb
      rw [map_one,ite_eq_right (show L.slot L.pivot ≠ L.strip b e i from fun g =>
        hb (Prod.mk.inj (L.col.injective g)).1.symm)]
      exact one_apply
  case other he =>
    rw [Shelf.fill_other _ _ he, ite_eq_right (fun g => he ⟨_, g⟩)]
  case row i _ he =>
    rw [Shelf.fill_row _ _ he, ite_eq_right (show L.slot L.pivot ≠ i from fun g => he ⟨_,g⟩)]
    rfl

end Projector
end OAI.NumberTheory.Langlands.LatticeModifications.Pin
