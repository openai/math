module

public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Defs
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Rel

/-!
# Varying the donor bound in a fixed period
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Period

open Matrix

variable {p : ℕ} [Fact p.Prime]
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open Compression

@[ext]
lemma ext {Λ Λ' : Period ι} (hr : Λ.real = Λ'.real) (hf : ∀ p [Fact p.Prime], Λ.fin p = Λ'.fin p) :
    Λ = Λ' := by
  have : Λ.fin = Λ'.fin := by funext p hp; exact hf p
  cases Λ; cases Λ'; congr

variable (Λ : Period ι) {d g b g' b' : GL ι ℚ_[p]}

lemma eq_coords {x : Λ.ml} {y : ι → ℚ} :
    Λ.phys y = x.val.1 ↔ y = (Λ.coords x).val := by
  rw [← Λ.phys_coords, Λ.phys_injective.eq_iff]

@[simp] lemma mem_ml_phys {x : ι → ℚ} : (Λ.phys x, ()) ∈ Λ.ml ↔ x ∈ Λ.rat := by
  simp [Λ.mem_ml, Λ.phys_injective.eq_iff]

@[simp] lemma atP_fin : Λ.atP (Λ.fin p) = Λ := by
  refine ext rfl (fun q _ ↦ ?_)
  rcases eq_or_ne q p with rfl|h
  · rw [fin_atP]
  · rw [fin_atP_of_ne _ _ h]

@[simp] lemma atP_atP : (Λ.atP g).atP b = Λ.atP b := by
  refine ext rfl (fun q _ ↦ ?_)
  rcases eq_or_ne q p with rfl|h
  · simp
  · simp [fin_atP_of_ne _ _ h]

def awayRat (p : ℕ) : AddSubgroup (ι → ℚ) where
  carrier := {x | ∀ q [Fact q.Prime], q ≠ p → place ℚ_[q] x ∈ lat (Λ.fin q)}
  zero_mem' _ _ _ := by rw [map_zero]; exact zero_mem _
  add_mem' hx hy q _ h := by rw [map_add]; exact add_mem (hx q h) (hy q h)
  neg_mem' hx q _ h := by rw [map_neg]; exact neg_mem (hx q h)

lemma mem_rat_atP {x : ι → ℚ} :
    x ∈ (Λ.atP g).rat ↔ x ∈ Λ.awayRat p ∧ place ℚ_[p] x ∈ lat g := by
  refine ⟨fun h ↦ ⟨fun q _ hq ↦ ?_, ?_⟩, fun ⟨ha, hp⟩ q _ ↦ ?_⟩
  · simpa [fin_atP_of_ne _ _ hq] using h q
  · simpa using h p
  · rcases eq_or_ne q p with rfl|hq
    · simpa using hp
    · simpa [fin_atP_of_ne _ _ hq] using ha q hq

lemma rat_atP_mono (h : lat b ≤ lat g) : (Λ.atP b).rat ≤ (Λ.atP g).rat :=
  fun _ hx ↦ (Λ.mem_rat_atP).mpr ((Λ.mem_rat_atP.mp hx).imp_right (fun hx ↦ h hx))

lemma ml_atP_mono (h : lat b ≤ lat g) : (Λ.atP b).ml ≤ (Λ.atP g).ml :=
  AddSubgroup.map_mono (Λ.rat_atP_mono h)

lemma mem_ml_atP {x : (Λ.atP g).ml} :
    x.val ∈ (Λ.atP b).ml ↔ (Λ.projP g x).val ∈ lat b := by
  have hc : ∀ y : ι → ℚ, Λ.phys y = x.val.1 ↔ y = ((Λ.atP g).coords x).val :=
    fun _ ↦ eq_coords (Λ.atP g)
  have ha := (Λ.mem_rat_atP.mp ((Λ.atP g).coords x).property).1
  simp [mem_ml, hc, mem_rat_atP, ha, projP_val]

lemma mark_J : (Λ.mark g b).J = (Λ.atP g).ml := rfl

lemma mark_digit (x : (Λ.atP g).ml) :
    (Λ.mark g b).digit x = digit g b (Λ.projP g x) := rfl

lemma mark_digit_eq_zero (x : (Λ.atP g).ml) :
    (Λ.mark g b).digit x = 0 ↔ x.val ∈ (Λ.atP b).ml := by
  rw [mark_digit, digit_eq_zero, Λ.mem_ml_atP]

lemma mark_J0 (h : lat b ≤ lat g) : (Λ.mark g b).J0 = (Λ.atP b).ml := by
  ext x
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (Λ.mark_digit_eq_zero x).mp hx
  · intro hx
    exact ⟨⟨x, Λ.ml_atP_mono h hx⟩, (Λ.mark_digit_eq_zero _).mpr hx, rfl⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma mark_digit_mono (hg : lat g ≤ lat g') (hb : lat b ≤ lat b') (x : (Λ.atP g).ml) :
    relMono hg hb ((Λ.mark g b).digit x) =
      (Λ.mark g' b').digit ⟨x.val, Λ.ml_atP_mono hg x.property⟩ := by
  let x' : (Λ.atP g').ml := ⟨x.val, Λ.ml_atP_mono hg x.property⟩
  have hc : ((Λ.atP g).coords x).val = ((Λ.atP g').coords x').val :=
    ((Λ.atP g').eq_coords).mp ((Λ.atP g).phys_coords x)
  have ht : (Λ.projP g x).val = (Λ.projP g' x').val := by
    rw [projP_val, projP_val, hc]
  rw [mark_digit, mark_digit, relMono_digit]
  exact congrArg (digit g' b') (Subtype.ext ht)

def projAt (h : Λ.fin p = g) : Λ.ml →+ lat g :=
  ((place ℚ_[p]).toAddMonoidHom.comp
    (Λ.rat.subtype.comp Λ.coords.toAddMonoidHom)).codRestrict
    _ fun x ↦ h ▸ (Λ.coords x).property p

lemma projAt_val (h : Λ.fin p = g) (x : Λ.ml) :
    (Λ.projAt h x).val = place ℚ_[p] (Λ.coords x) := rfl

def markAt (h : Λ.fin p = g) (b : GL ι ℚ_[p]) :
    Mark ι Unit (.ofFinite (Rel g b)) where
  J := Λ.ml
  digit := (digit g b).toAddMonoidHom.comp (Λ.projAt h)

lemma mark_eq_markAt : Λ.mark g b = (Λ.atP g).markAt (fin_atP ..) b := rfl

lemma markAt_ext {Λ Λ' : Period ι} (h : Λ.fin p = g) (h' : Λ'.fin p = g)
    (he : Λ = Λ') : Λ.markAt h b = Λ'.markAt h' b := by subst Λ'; rfl

@[simp] lemma mark_atP : (Λ.atP d).mark g b = Λ.mark g b := by
  rw [mark_eq_markAt, mark_eq_markAt]
  exact markAt_ext _ _ (atP_atP _)

def proj (p : ℕ) [Fact p.Prime] : Λ.ml →+ lat (Λ.fin p) := Λ.projAt rfl

lemma proj_val (x : Λ.ml) : (Λ.proj p x).val = place ℚ_[p] (Λ.coords x) := rfl

def directMark (b : GL ι ℚ_[p]) : Mark ι Unit (.ofFinite (Rel (Λ.fin p) b)) :=
  Λ.markAt rfl b

lemma directMark_eq : Λ.directMark b = Λ.mark (Λ.fin p) b := by
  rw [directMark, mark_eq_markAt]
  exact markAt_ext _ _ (atP_fin _).symm

lemma directMark_J : (Λ.directMark b).J = Λ.ml := rfl

lemma directMark_digit (x : Λ.ml) :
    (Λ.directMark b).digit x = digit (Λ.fin p) b (Λ.proj p x) := rfl

lemma directMark_J0 (h : lat b ≤ lat (Λ.fin p)) : (Λ.directMark b).J0 = (Λ.atP b).ml := by
  rw [directMark_eq, mark_J0 Λ h]

end OAI.NumberTheory.Langlands.LatticeModifications.Period
