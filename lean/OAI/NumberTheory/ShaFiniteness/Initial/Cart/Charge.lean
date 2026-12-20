module
public import OAI.NumberTheory.ShaFiniteness.Initial.Cart.Tuple
public import OAI.NumberTheory.EllipticRank.Rebase.Segment

/-!
# Diminishing charge increments

Apply the spell grading to assemble two column families over one
common family. The charge increment is subadditive because the common family
surjects. We use standard finite iteration; the iteration count does not
have to be bounded independently of the field.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

open SaleRow

namespace Plates

variable (z : Plates true)
variable {X Y Z A : z.C.Obj}

/-- Charge for a cut with a column family. -/
def charge (f : X ⟶ₕ Z) (S : Z.Sub) :=
  z.height (f.preimage S).zone - z.height X.num

theorem charge_spell {f : X ⟶ₕ Z} {g : Y ⟶ₕ Z} {i : X ⟶ₕ Y}
    (p : Spell i) (e : g.comp i = f) (r : f.Surjective) (S : Z.Sub) :
    z.charge f S ≤ z.charge g S := by
  have h := z.segment_rule p e (le_top (a := S)) (r.image_preimage ⊤)
  rw [Hom.preimage_top,Hom.preimage_top,inf_top_eq] at h
  exact h

theorem charge_difference {f : X ⟶ₕ Z} {g : Y ⟶ₕ Z} {i : X ⟶ₕ Y}
    (p : Spell i) (e : g.comp i = f) (r : f.Surjective)
    {S L : Z.Sub} (h : S ≤ L) (U : Z.Sub) :
    z.height (g.preimage L).zone - z.height (g.preimage U).zone ≤
      z.height (f.preimage L).zone - z.height (f.preimage U).zone +
      (z.charge g S - z.charge f S) := by
  have a := z.segment_rule p e h (r.image_preimage L)
  have b := z.charge_spell p e r U
  rw [inf_eq_left.mpr (f.preimage_mono h)] at a
  unfold charge at *
  linarith

theorem less_increment {f : X ⟶ₕ Z} {g : Y ⟶ₕ Z} {i : X ⟶ₕ Y}
    (p : Spell i) (e : g.comp i = f) (r : f.Surjective)
    (a : A ⟶ₕ Z) (S : Z.Sub) :
    z.charge (a.copair g) S - z.charge g S ≤ z.charge (a.copair f) S - z.charge f S := by
  let j := (Hom.fst A X).pair (i.comp (Hom.snd ..))
  let K := (a.copair f).preimage S
  let L := (⊥ : A.Sub).prod (g.preimage S)
  have both : K ⊓ j.preimage L = (⊥ : A.Sub).prod (f.preimage S) := by
    ext x
    simp [j,K,L,← e]
    by_cases h : x.fst = 0 <;> simp [h]
  have spread : j.image K ⊔ L = (a.copair g).preimage S := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rw [Hom.image_le,← Hom.preimage_comp]
      have sq : (a.copair g).comp j = a.copair f := by
        ext; simp [j,← e]
      rw [sq]
    · intro _ x hx
      simp [L] at hx
      simpa [hx.1] using hx.2
    · intro _ x hx
      obtain ⟨y,hy⟩ := r (g x.snd)
      have m : x.fst.pair y ∈ₕ K := by simpa [K,hy] using hx
      refine Sub.mem_sup.mpr ⟨_, j.mem_image_of_mem m, x - j (x.fst.pair y), ?_, by abel⟩
      have h : g (i y) = g x.snd := by rwa [← Hom.comp_apply,e]
      simp [L,j,h]
  have h := z.spell_rule (show Spell j from .pair (.fst ..) (.comp p (.snd ..))) K L
  have ph {w v} (u : z.C.Zone w) (v' : z.C.Zone v) :
      z.height (u.prod v') = z.height u + z.height v' := z.Q.ht_prod ..
  rw [both,spread] at h
  change z.height (((⊥ : A.Sub).zone).prod _) + _ ≤
    z.height ((a.copair f).preimage S).zone + z.height (((⊥ : A.Sub).zone).prod _) at h
  rw [ph,ph] at h
  unfold charge
  rw [show (A ×ₕ X).num = A.num.prod X.num from rfl,
    show (A ×ₕ Y).num = A.num.prod Y.num from rfl,ph,ph]
  linarith

variable {f : X ⟶ₕ Z}

theorem total_columns (r : f.Surjective) (b : Y ⟶ₕ Z) :
    (b.copair f).Surjective := by
  intro _ x
  obtain ⟨y,h⟩ := r x
  exact ⟨El.pair 0 y,by simp [h]⟩

def increment (f : X ⟶ₕ Z) (S : Z.Sub) (a : A ⟶ₕ Z) :=
  z.charge (a.copair f) S - z.charge f S

theorem increment_copair (r : f.Surjective) (S : Z.Sub) (a : A ⟶ₕ Z) (b : Y ⟶ₕ Z) :
    z.increment f S (a.copair b) ≤ z.increment f S a + z.increment f S b := by
  have d := z.less_increment (g := b.copair f)
    (.pair (.zero X Y) (.id _)) (by ext; simp) r a S
  have i : z.charge ((a.copair b).copair f) S ≤ z.charge (a.copair (b.copair f)) S :=
    z.charge_spell
      (.pair (.comp (.fst ..) (.fst ..))
        (.pair (.comp (.snd ..) (.fst ..)) (.snd ..)))
      (by ext; simp [add_assoc]) (z.total_columns r _) S
  unfold increment
  linarith

open ScaleSeq

theorem increment_stripe {n} (r : f.Surjective) (S : Z.Sub)
    (a : Fin (n+1) → (A ⟶ₕ Z))
    (h : ∀ i, (z.increment f S (a i)).val ≤ₐ[Ej 12] 0) :
    (z.increment f S (stripe a)).val ≤ₐ[Ej 12] 0 := by
  induction n with
  | zero => exact h 0
  | succ _ ih =>
    let b := stripe (fun i => a i.succ)
    have h' : (z.increment f S b).val ≤ₐ[Ej 12] 0 := ih _ (fun i => h i.succ)
    change (z.increment f S ((a 0).copair b)).val ≤ₐ[Ej 12] 0
    rtrop only [z.increment_copair r S (a 0) b,h',h 0]

end Plates
end OAI.NumberTheory.RankCircuits.Square
