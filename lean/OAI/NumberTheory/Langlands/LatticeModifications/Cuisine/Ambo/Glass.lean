module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ambo.Mirror
public import OAI.NumberTheory.Langlands.LatticeModifications.Stays
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.CubeMeal
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.CubeNat

/-!
# Cargo-backed mirror

On a watch with spectator we add its cargo to every context seed.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ambo

open Supply PIT Cache.Freight
open scoped Ac

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]

private abbrev crate (b : Batch M.N) : Sheet M.N D :=
  ⟨cargo b,0⟩

private abbrev addOn (b : Batch M.N) (x : Context M D) : Context M D :=
  { x with pre := x.pre * crate b }

private lemma addOn_tag (b : Batch M.N) (x : Context M D) :
    (addOn b x).sheet.tag = x.sheet.tag := by
  rw [Context.tag,Context.tag]
  exact add_zero _

private lemma contracted {s : Station I} {b : Batch M.N}
    (k : ∃ c, ∀ᶠ i in s.U.f, (M.bench i).rank (M.value b i) ≤ c)
    {x : Context M D} (o : x.OK s) {B} (u : x.Use s B) :
    (addOn b x).OK s ∧ (addOn b x).Use s B := by
  have p := Parcel.one (M := M) (s := s) (r := openLane I) (D := D)
  have c : FreeParcel (D := D) s (crate b) := by
    refine ⟨⟨p.approaches,p.allowed,p.term⟩,p.usage,k.imp fun _ e => ?_⟩
    filter_upwards [e] with i h
    change (∑ _ : Unit, (M.bench i).rank (M.value b i)) ≤ _
    simpa
  have empty : (crate (D := D) b).box.use = _ :=
    show _ = (fun _ => ∅) from Batch.use_unit (N := M.N)
  have fresh : Fresh s.U x.pre.box (crate (D := D) b).box := by
    unfold Fresh
    rw [empty]
    exact .of_forall fun _ => Finset.disjoint_empty_right _
  have sub : ∀ᶠ i in s.U.f, (addOn b x).pre.box.use i ⊆ x.pre.box.use i :=
    (o.parcel.clean.use_mul c.clean).mono fun _ e => e.trans (by rw [empty]; simp)
  exact ⟨⟨o.stamp,o.parcel.mul c fresh,o.before.mono sub⟩,
    (sub.and u.1).mono (fun _ e => e.2.mono_left e.1), u.2⟩

variable [Serre.Available.{0}] {Z : Type}

private lemma ribbon {U : UFrame I} {p : Lamps M} {a b c d : Batch M.N}
    {f : Tape M a b} {g : Tape M c d} {i : Tape M a c} {j : Tape M b d}
    (hi : (mealMap U p i).IsIso) (hj : (mealMap U p j).IsIso)
    (sq : f.seq j = i.seq g) :
    mealMap U p f ≫ₐ mealMap U p j = mealMap U p i ≫ₐ mealMap U p g := by
  have zero {x} (n : ¬ (plank U p).ok (glow p x)) : IsZeroA (meal U p x) := by
    rw [meal,ULPlan.totalObj,dite_eq_right n]
    exact IsZeroA.zero _
  by_cases n : (plank U p).ok (glow p c)
  · by_cases m : (plank U p).ok (glow p b)
    · rw [← mealMap_seq _ _ m,sq,mealMap_seq _ _ n]
    · have z := (zero m).of_iso hj.iso.symm
      exact (z.eq_to _).trans (z.eq_to _).symm
  · have z := (zero n).of_iso hi.iso
    exact (z.eq_from _).trans (z.eq_from _).symm

variable {j : Ambo M D} {e : Edict M D ι} {o : Office M D}
  {w : Wage e.st.U o.lamp Z}

public lemma mirror_full (wj : j.watch = .full) (x) : Nonempty (j.Mirror e o w x) := by
  obtain ⟨⟨⟩,_⟩ := j
  · exact ⟨{
      y := x
      map := fun _ => .id _ _
      tag := rfl
      visible := id
      iso := fun _ => by change (mealMap _ _ (.id _ _)).IsIso; rw [mealMap_id]; exact .aid _
      square := fun _ _ _ => by
        change _ ≫ₐ mealMap _ _ (.id _ _) = mealMap _ _ (.id _ _) ≫ₐ _
        erw [mealMap_id,mealMap_id,Mor.aid_seq,Mor.seq_aid]
        rfl
    }⟩
  · cases wj

public lemma mirror_pair {d y b} (wj : j.watch = .pair d y b) {A : Finset ℕ}
    (solo : M.SoloSlot e.st.U)
    (sep : Disjoint A e.st.F.slots)
    (stay : b.Stays e.st.U A)
    (k : ∃ c, ∀ᶠ i in e.st.U.f, (M.bench i).rank (M.value b i) ≤ c)
    (x) : Nonempty (j.Mirror e o w x) := by
  obtain ⟨watch,tail⟩ := j
  cases wj
  let i p := banner d b x.stamp.batch x.pre.box p
  have iso {p} (a : PierPoint e x p) :
      (mealMap e.st.U o.lamp (i p.box)).IsIso :=
    banner_iso d _ solo sep stay (a.lit.1.choose_spec.toClear.stays)
  refine ⟨{
    y := addOn b x
    map := fun p => i p.box
    tag := addOn_tag b x
    iso := fun a => iso a.1
    square := fun u v f => ribbon (iso u.1) (iso v.1) (banner_x d (f.tape _) b ..).symm
    visible := ?_
  }⟩
  rintro p ⟨⟨a,u,q,l⟩,s,r⟩
  obtain ⟨a,u⟩ := contracted k a u
  refine ⟨⟨a,u,q,?_⟩,s,?_⟩ <;> rw [Sheet.mul_tag,addOn_tag]
  · exact l
  · exact r

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ambo
