module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.HubScalar
public import OAI.NumberTheory.Langlands.BiproData.BiproBuild
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Cross
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Mask registers for sessions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open CategoryTheory.Langlands

open scoped Ac

variable {S : Ac.{0}} [Tensor S]

/-- Biproduct structure on a registered wire. Projections
and inclusions are definitionally `regProj`, `regIncl`. -/
@[instance_reducible] def regData (Y : S) (ι : Type) [Finite ι] :
    BiproData (fun _ : ι => Y) :=
  ((tLeft Y).mapBipro (biproData (fun _ : ι => tUnit S))).replace
    (fun _ => (tRUnit Y).symm)

variable {ι ι' : Type} [Finite ι] [Finite ι']

/-- Copy out to more registers. -/
def regCopy (S : Ac.{0}) [Tensor S] (f : ι' → ι) : Mor (reg S ι) (reg S ι') :=
  bipro.lift fun j => bipro.proj _ (f j)

theorem regCopy_proj (Y : S) (f : ι' → ι) (j : ι') :
    Y ◁ₐ regCopy S f ≫ₐ regProj Y j = regProj Y (f j) := by
  let l := tLeft Y
  change l.map (bipro.lift _) ≫ₐ l.map _ ≫ₐ _ = _
  erw [← Mor.seq_assoc, ← l.map_seq, bipro.lift_proj]
  rfl

theorem regProj_nat {X Y : S} (f : Mor X Y) (i : ι) :
    f ▷ₐ reg S ι ≫ₐ regProj Y i = regProj X i ≫ₐ f := by
  unfold regProj
  erw [← Mor.seq_assoc, wr_seq_wl, ← wl_seq_wr, Mor.seq_assoc, tRUnit_nat,
    Mor.seq_assoc]

theorem assoc_regProj (X Y : S) (i : ι) :
    (tAssoc _ _ _).hom ≫ₐ X ◁ₐ regProj Y i = regProj (X ⊗ₒ Y) i := by
  unfold regProj
  erw [wl_seq, ← Mor.seq_assoc, ← assoc_wl, Mor.seq_assoc, tAssoc_tRUnit]

theorem cross_regProj (X Y : S) (i : ι) :
    (cross X Y (reg S ι)).hom ≫ₐ Y ◁ₐ regProj X i =
      X ◁ₐ regProj Y i ≫ₐ (tBraid X Y).hom := by
  rw [cross_hom, Mor.seq_assoc, Mor.seq_assoc, assoc_regProj, regProj_nat, ← assoc_regProj,
    Mor.seq_assoc, IsoA.inv_hom_seq]

variable [Abel S] [Measured S]
  {x : Hall S} {y : Hall S} {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}

variable {b : Base S} {Y : S}

/-- Register a contribution family. -/
def Offer.enter (a : Offer b Y M) (p : Finpartition Ω) :
    Request b (Y ⊗ₒ reg S p.parts) where
  tgt := a.tgt
  arrow := ((b.w.mapBipro (regData Y _)).iso.hom) ≫ₐ bipro.desc fun i => a.arrow i

theorem Offer.enter_incl (a : Offer b Y M) (p : Finpartition Ω) (i : p.parts) :
    b.w.map (regIncl Y i) ≫ₐ (a.enter p).arrow = a.arrow i := by
  let B := b.w.mapBipro (regData Y p.parts)
  change B.incl i ≫ₐ B.iso.hom ≫ₐ bipro.desc _ = _
  erw [← Mor.seq_assoc, B.incl_iso_hom, bipro.incl_desc]

theorem Atom.output_enter {h : House S} (a : Atom h) (u : Offer h.toBase Y M)
    (p : Finpartition Ω) (i : p.parts) :
    h.real.map (a.wire ◁ₐ regIncl Y i) ≫ₐ a.output (u.enter p).arrow =
      a.output (u.arrow i) := by
  unfold output
  have r : h.real.map (a.wire ◁ₐ regIncl Y i) ≫ₐ (a.run _).hom =
      (a.run _).hom ≫ₐ a.view.map (h.w.map (regIncl Y i)) :=
    a.compare.natural (regIncl Y i)
  rw [← Mor.seq_assoc, r, Mor.seq_assoc, ← AF.map_seq, u.enter_incl]
  rfl

namespace Deal

theorem mask_codim (d : Deal x y M) (i j) (p : Finpartition Ω) :
    len S (d.mask i j p).quot = ∑ a ∈ p.parts, len S (d.ker i j a).quot := by
  refine (biproCodim ((tLeft (x.wire i)).mapBipro (regData (y.wire j) p.parts))
    (fun a => d.ker i j a)).trans ?_
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_attach _ (fun a => len S (d.ker i j a).quot)

theorem mask_swap (d : Deal x y M) (i j) (p : Finpartition Ω) :
    d.swap.mask j i p = (cross _ _ _).hom.pull (d.mask i j p) := by
  simp only [mask, swap, pull_meet, ← Mor.seq_pull, cross_regProj]

variable {p q : Finpartition Ω} {d : Deal x y M}

/-- Copy along a refinement. -/
theorem mask_pull (h : d.Proper) (i j)
    (f : q.parts → p.parts) (hf : ∀ a : q.parts, (a : M) ≤ f a) :
    (x.wire i ◁ₐ y.wire j ◁ₐ regCopy S f).pull (d.mask i j q) = d.mask i j p := by
  rw [mask, pull_meet, mask]
  simp only [← Mor.seq_pull, ← wl_seq, regCopy_proj]
  apply le_antisymm
  · refine le_meet.mpr fun b => ?_
    let k (m : M) := (x.wire i ◁ₐ regProj (y.wire j) b).pull (d.ker i j m)
    change _ ≤ k b
    classical
    have e : (b : M) = q.parts.sup id ⊓ b := by rw [q.sup_parts, inf_eq_right.mpr (p.le b.prop)]
    rw [e]
    let G := meet (fun a => (x.wire i ◁ₐ regProj (y.wire j) (f a)).pull (d.ker i j (a : M)))
    suffices ∀ t : Finset M, t ⊆ q.parts → G ≤ k (t.sup id ⊓ b) from this _ le_rfl
    intro t
    induction t using Finset.induction_on with
    | empty => simp [k, h.bot]
    | @insert a t _ ih =>
      intro ht
      obtain ⟨ha, ht⟩ := Finset.insert_subset_iff.mp ht
      rw [Finset.sup_insert, id_eq, inf_sup_right]
      unfold k
      rw [h.sup, Mor.pull_inf]
      refine le_inf ?_ (ih ht)
      by_cases eq : f ⟨a, ha⟩ = b
      · have hab : a ≤ (b : M) := eq ▸ hf ⟨a, ha⟩
        rw [inf_of_le_left hab, ← eq]
        exact meet_le _ (⟨a, ha⟩ : q.parts)
      · have hab : Disjoint a (b : M) :=
          (p.disjoint (f ⟨a, ha⟩).prop b.prop (by simpa using eq)).mono_left (hf ⟨a, ha⟩)
        rw [hab.eq_bot, h.bot, Mor.pull_top]
        exact le_top
  · refine le_meet.mpr fun a => (meet_le _ (f a)).trans ?_
    refine Mor.pull_mono _ ?_
    rw [← inf_eq_right, inf_comm, ← h.sup]
    rw [sup_eq_left.mpr (hf a)]

end Deal

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
