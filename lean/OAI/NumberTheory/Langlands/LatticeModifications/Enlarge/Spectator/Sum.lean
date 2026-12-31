module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Spectator.Formula
public import OAI.NumberTheory.Langlands.LatticeModifications.Encore.Note
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Montage
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Spectator.Append

/-!
# Sum of observations

Reading at repeated labels through a spectator comparison. Compare
Paper 4, `pairing` lines 316–330.

* `sum`: the comparison β represents the sum reading if it represents
  each summand reading.
* `sum_note`: likewise for hearing an erasure at the sum.
* `via_sum`, `via_sum_run`: readings via change of coefficients,
  commuting with sum.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Spectator

open scoped Ac
open ActionA Encore Pair

variable {I : Type} [Finite I] {S D E : Ac.{0}} {F : AF S E} {X : I → S}

private lemma inv_proj {Y : I → E} (e : ∀ i, IsoA (F (X i)) (Y i)) (i : I) :
    (multi F e).inv ≫ₐ F.map (bipro.proj X i) =
      bipro.proj Y i ≫ₐ (e i).inv := by
  apply (multi F e).hom_isIso.cancel_left.mp
  rw [IsoA.hom_inv_seq, raₐ% multi_proj, IsoA.hom_inv, Mor.seq_aid]

section

variable [Tensor S] {x : ActionA D S} {y : ActionA E S} {W : D} {w : AF S D}
  {β : AI w (x.left W)} {Γ : I → AF D E}
  (m : ∀ i, x.ModData y (Γ i)) (z : (regular S).ModData y F)
  (e : ∀ i, IsoA (F (X i)) (Γ i W))

-- To read an overtone on a sum, read after projection.
private lemma project (b : S) (i : I) :
    overtone (choirMod m) z (multi F e).inv b ≫ₐ F.map (bipro.proj X i ▷ₐ b) =
      bipro.proj (fun i => Γ i (x W b)) i ≫ₐ overtone (m i) z (e i).inv b := by
  have q : ((choirMod m).move W b).inv ≫ₐ
      y.map (bipro.proj (fun i => Γ i W) i) (aid b) =
        bipro.proj _ i ≫ₐ ((m i).move W b).inv :=
    inv_proj (F := y.right b) (fun i => (m i).move W b) i
  unfold overtone
  rw [← z.active.wr_passive, Mor.seq_assoc,
    ← z.aug_map (inv_proj e i).symm, raₐ% q]

private lemma proj_ext (b : S) {A : E} {f g : Mor A (F (bipro X ⊗ₒ b))}
    (h : ∀ i, f ≫ₐ F.map (bipro.proj X i ▷ₐ b) = g ≫ₐ F.map (bipro.proj X i ▷ₐ b)) :
    f = g := by
  apply (((tRight b).seq F).biproIso X).hom_isIso.cancel_right.mp
  exact bipro.ext_in fun i => by
    rw [Mor.seq_assoc, Mor.seq_assoc, AF.biproIso_hom_proj]
    exact h i

variable {m z e}

/-- Compatibility on a finite sum given compatibility on each summand. -/
lemma sum
    {r : ∀ (i : I) (b : S), IsoA (F (X i ⊗ₒ b)) (Γ i (w b))}
    (h : ∀ i, Represents β (m i) z (e i) (r i)) :
    Represents β (choirMod m) z (multi F e)
      (fun b => multi ((tRight b).seq F) (fun i => r i b)) := by
  refine represents_iff.mpr fun b => proj_ext b fun i => ?_
  change (bipro.map _ ≫ₐ _) ≫ₐ _ = _
  erw [Mor.seq_assoc, project, raₐ% bipro.map_proj,
    represents_iff.mp (h i)]
  exact (inv_proj (F := (tRight b).seq F) (fun i => r i b) i).symm

lemma sum_note {A : Active F} {a b : S}
    {p : Mor (F a) (F b)} {u : Mor (x W a) (x W b)}
    (h : ∀ i, Note (m i) z A (e i).inv p u) :
    Note (choirMod m) z A (multi F e).inv p u := by
  refine proj_ext b fun i => ?_
  change (bipro.map _ ≫ₐ _) ≫ₐ _ = _
  rw [Mor.seq_assoc, project, raₐ% bipro.map_proj, h i]
  symm
  rw [Mor.seq_assoc, A.wl_natural, raₐ% project]

end

variable {D' E' : Ac.{0}} {Γ : I → AF D E} {Γ' : I → AF D' E'}
  {j : AF D D'} {ℓ : AF E E'} {W : D}
  (R : ∀ i, AI ((Γ i).seq ℓ) (j.seq (Γ' i)))
  (v : Variant F ℓ)

/-- Reading via coefficient change and sum of the comparison is the
same as sum of individual readings via coefficient change. -/
lemma via_sum (e : ∀ i, IsoA (F (X i)) (Γ i W)) :
    via (sumSquare R) (multi F e) =
    multi v.af (fun i => via (R i) (e i)) := by
  refine IsoA.ext (bipro.ext_in fun i => ?_)
  change (ℓ.map _ ≫ₐ (multi ℓ _).hom) ≫ₐ _ = _
  erw [Mor.seq_assoc, multi_proj, ← raₐ% ℓ.map_seq, multi_proj, raₐ% ℓ.map_seq,
    multi_proj, v.af_map]
  rfl

variable [Tensor S]

/-- The same with spectator. -/
lemma via_sum_run (b : S) (r : ∀ i, IsoA (F (X i ⊗ₒ b)) (Γ i W)) :
    via (sumSquare R) (multi ((tRight b).seq F) r) =
    multi ((tRight b).seq v.af) (fun i => via (R i) (r i)) := by
  let u : Variant ((tRight b).seq F) ℓ :=
    ⟨fun f => v.map ((tRight b).map f), fun f => v.eqn _⟩
  exact via_sum R u r

variable {R v} {w : AF S D}
  {x : ActionA D' S} {y : ActionA E' S}
  {β : AI (w.seq j) (x.left (j W))}
  {m : ∀ i, x.ModData y (Γ' i)} {z : (regular S).ModData y v.af}
  {e : ∀ i, IsoA (F (X i)) (Γ i W)}
  {r : ∀ (i : I) (b : S), IsoA (F (X i ⊗ₒ b)) (Γ i (w b))}

/-- Thus compatibility also sums in this reading convention. -/
lemma represents_via_sum
    (h : ∀ i, Represents β (m i) z (via (R i) (e i)) (fun b => via (R i) (r i b))) :
    Represents β (choirMod m) z
      (via (sumSquare R) (multi F e))
      (fun b => via (sumSquare R) (multi ((tRight b).seq F) (fun i => r i b))) := by
  simp only [via_sum_run R v, via_sum R v]
  exact sum h

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Spectator
