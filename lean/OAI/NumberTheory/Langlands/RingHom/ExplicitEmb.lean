module

public import OAI.NumberTheory.Langlands.RingHom.ExplicitTower

/-! Embeddings into an explicit Galois extension are a coset space. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.RingHom
open _root_.RingHom
open Langlands

open Function

variable {K L M : Type*} [Field K] [Field L] [Field M]
  {f : K →+* L}
  (i : K →+* M) (j : M →+* L) (eqn : j.comp i = f)

include eqn in
theorem Finite.tower (hf : f.Finite) : j.Finite := by
  rw [← eqn] at hf
  exact hf.of_comp_finite

theorem index_galIncl (hf : f.IsGalois) (fin : f.Finite) :
    (galIncl i j eqn).range.index = i.degree := by
  have fj := fin.tower i j eqn
  have c := (galIncl i j eqn).range.card_mul_index
  have hcard : Nat.card (galIncl i j eqn).range = Nat.card j.Gal :=
    Nat.card_range_of_injective (galIncl_injective i j eqn)
  rw [hcard, (hf.tower i j eqn).card_gal fj, hf.card_gal fin, mul_comm] at c
  have he : f.degree = i.degree * j.degree := by rw [← eqn, degree_comp]
  exact Nat.eq_of_mul_eq_mul_right fj.degree_pos (c.trans he)

theorem coset_eq_iff (g h : f.Gal) :
    (g : f.Gal ⧸ (galIncl i j eqn).range) = h ↔
      g.toRingHom.comp j = h.toRingHom.comp j := by
  rw [QuotientGroup.eq, mem_range_galIncl]
  constructor
  · intro e
    ext x
    have hh := congrArg g (e x)
    rw [Gal.mul_apply, Gal.apply_inv_apply] at hh
    exact hh.symm
  · intro e x
    have ee : g (j x) = h (j x) := DFunLike.congr_fun e x
    rw [Gal.mul_apply, ← ee, Gal.inv_apply_apply]

/-- Cosets classify embeddings. -/
def IsGalois.cosetEquiv (hf : f.IsGalois) :
    (f.Gal ⧸ (galIncl i j eqn).range) ≃ { k : M →+* L // k.comp i = f } :=
  Equiv.ofBijective (fun q => ⟨q.out.toRingHom.comp j, by
    ext x
    change q.out ((j.comp i) x) = _
    rw [eqn]; exact q.out.fix _⟩)
  ⟨by
    intro q r e
    simpa using (coset_eq_iff i j eqn q.out r.out).mpr (congrArg Subtype.val e), by
    rintro ⟨k, hk⟩
    obtain ⟨g, hg⟩ := hf.exists_post i j k eqn hk
    refine ⟨g, Subtype.ext ?_⟩
    exact ((coset_eq_iff i j eqn _ _).mp (Quotient.out_eq _)).trans (RingHom.ext hg)⟩

theorem cosetEquiv_mk (hf : f.IsGalois) (g : f.Gal) :
    (hf.cosetEquiv i j eqn g).val = g.toRingHom.comp j :=
  (coset_eq_iff i j eqn _ _).mp (Quotient.out_eq _)

include eqn in
theorem IsGalois.card_emb (hf : f.IsGalois) (fin : f.Finite) :
    Nat.card { k : M →+* L // k.comp i = f } = i.degree := by
  rw [← Nat.card_congr (hf.cosetEquiv i j eqn)]
  exact index_galIncl _ _ _ hf fin

end OAI.NumberTheory.Langlands.RingHom
