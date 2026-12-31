module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Ball.Residue
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Stack
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rated

/-!
# Fresh slots from samples
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.Sample

open Thread

private lemma split_lemma {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (h : Function.Surjective f) :
    ∃ K : Type, ∃ e : A ≃ K × B, ∀ a, (e a).2 = f a := by
  choose s hs using h
  let K := {a // f a = 0}
  refine ⟨K, ⟨fun a => (⟨a - s (f a), by rw [map_sub, hs, sub_self]⟩, f a),
    fun (k,b) => k.1 + s b, fun a => sub_add_cancel _ _, ?_⟩, fun a => rfl⟩
  rintro ⟨⟨k,hk⟩, b⟩
  simp [hk, hs]

public section

variable {p : ℕ} [Fact p.Prime] [Bose.FreshAPI] {T : Thermal (Cp p)}
  (r : T.Rated) {n : ℕ} (A : Sample p n)
include r

/-- Freshness, even after same-residue replacements. -/
lemma fresh {ι L K : Type} [Nonempty L] (e : L ≃ K × (ι → A))
    (z : ι → L → Cp p)
    (h : ∀ i x, ‖z i x - A.lift ((e x).2 i)‖ < 1) :
    T.Fresh (Nat.card A.residue) (fun _ => z) := by
  obtain ⟨K',d,hd⟩ := split_lemma (A.reduce (Nat.zero_le n)).toAddMonoidHom (A.reduce_surj _)
  let E := (Equiv.arrowCongr (Equiv.refl ι) d).trans (Equiv.arrowProdEquivProdArrow ..)
  have hz (i) (x) : ‖z i x‖ ≤ 1 := by
    rw [← sub_add_cancel (z i x) (A.lift ((e x).2 i))]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h i x).le (A.lift _).property)
  apply r.fresh hz ((Ball.resEquiv p).toRingHom.comp A.residue.embed)
    ((e.trans (Equiv.prodCongr (Equiv.refl K) E)).trans (Equiv.prodAssoc ..).symm)
  intro i x
  let a := (e x).2 i
  let b : Whole p := ⟨z i x,hz i x⟩
  change _ = Ball.resEquiv p (A.residue.embed (d a).2)
  rw [hd]
  have eq : Ball.proj p 0 b = Ball.proj p 0 (A.lift a) :=
    Ball.eq_iff_zero.mpr (h i x)
  calc
    _ = Ball.resEquiv p (Ball.proj p 0 b) := (Ball.resEquiv_proj p b).symm
    _ = _ := by
      rw [eq,← Ball.reduce_proj p (Nat.zero_le n),proj_lift]; rfl

lemma slot_of (z : A → Cp p) (h : ∀ x, ‖z x - A.lift x‖ < 1) :
    T.Slot (Nat.card A.residue) (fun _ => z) :=
  fresh r A (((Equiv.prodUnique A Unit).symm.trans (Equiv.prodComm ..)).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.funUnique Unit A).symm))
    _ fun _ x => h x

lemma slot :
    T.Slot (Nat.card A.residue) (fun _ x => (A.lift x : Cp p)) :=
  slot_of r A _ (by simp)

lemma stack_fresh (l : ℕ) (X : Type) [Nonempty X] (z : Fin l → Stack p l A × X → Cp p)
    (h : ∀ i x, ‖z i x - A.lift (x.1.coeff i)‖ < 1) :
    T.Fresh (Nat.card A.residue) (fun _ => z) :=
  fresh r A ((Equiv.prodComm ..).trans (Equiv.prodCongr (Equiv.refl X) (Stack.equiv p l))) z h

end
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.Sample
