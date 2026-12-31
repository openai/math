module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Sweeps

/-!
# Advancement from the cell-complex level
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory Supply PIT Filter
open scoped Ac

open DG DG.seq
section
variable {C D : TriCat.{0}}

structure Raise (j : C ⥤ D) (p : C → Prop) (X : C) where
  dst : C
  leg : X ⟶ dst
  iso : IsIso (j.map leg)
  ok : p dst

variable {j : C ⥤ D} {p : C → Prop} {X Y : C}

lemma Raise.next (x : Raise j p X) (f : X ⟶ Y)
    (ej : TriCat.Exact j) (adv : Reaches j p) :
    ∃ y : Raise j p Y, ∃ g, f ≫ y.leg = x.leg ≫ g := by
  obtain ⟨K,i,t⟩ := C.fiber x.leg
  obtain ⟨Z,k,s⟩ := C.cone (i ≫ f)
  obtain ⟨g,e⟩ := t.desc (k := f ≫ k) (by rw [← Category.assoc, s.comp])
  have hk := (ej s).iso₂ ((ej t).iso₂_iff.mp x.iso)
  obtain ⟨_,h,hh,hp⟩ := adv Z
  exact ⟨⟨_, k ≫ h, by rw [j.map_comp]; infer_instance, hp⟩, g ≫ h, by
    change f ≫ k ≫ h = _
    rw [← Category.assoc x.leg,e,Category.assoc]⟩
end

variable {R D : DGCat.{0}} [Stable D] {j : Enh R D}

def Over {X Y : Diag DG.seq R} (j : Enh R D) (f : X ⟶ Y) : Prop :=
  ∀ n, IsIso (j.h.map (atV f n))

lemma Over.perform {S : Diag DG.seq R → Prop} (c : ScriptCone S j)
    {X Y : (Scripts S).Obj} {f : X ⟶ Y}
    (h : Over j ((inputs S).h.map f)) : IsIso (c.apex.h.map f) := by
  apply c.tail
  unfold DG.seq.perform
  rw [DGCat.Obj.comp_h, Strict.enh_h]
  refine .of_forall fun n => ?_
  change IsIso (atV ((j.post DG.seq).h.map ((inputs S).h.map f)) n)
  rw [atV_post_enh]
  exact h n

lemma Over.pres {P : Price D.triCat} (dc : P.DirectComplete)
    {X Y : Diag DG.seq R} {f : X ⟶ Y} (h : Over j f)
    (x : P.Pres j X) : P.Pres j Y := by
  have : IsIso ((j.post DG.seq).h.map f) :=
    isIso_of_atV _ fun n => by rw [atV_post_enh]; exact h n
  exact (Price.stable_strongSeq dc).via_iso (asIso ((j.post DG.seq).h.map f)) x

variable [Stable R] {p : R.Obj → Prop}

lemma Reaches.over
    (adv : Reaches (C := R.triCat) (D := D.triCat) j.h p)
    (X : Diag DG.seq R) :
    ∃ (Y : Diag DG.seq R) (f : X ⟶ Y), Over j f ∧ ∀ n, p (Y.ob n) := by
  obtain ⟨_,u,hu,z⟩ := adv (X.ob 0)
  choose b k e using fun (n : ℕ) x => Raise.next x (X.step n) j.exact adv
  let y := @Nat.rec (fun n => Raise (C := R.triCat) (D := D.triCat) j.h p (X.ob n))
    ⟨_,u,hu,z⟩ b
  let Y := DG.seq.mk (fun n => (y n).dst) (fun n => k n (y n))
  obtain ⟨f,hf⟩ := DG.seq.full X Y (fun n => (y n).leg) (fun n => by
    dsimp only [Y]
    rw [DG.seq.mk_step]
    exact e n (y n))
  exact ⟨_,f,fun n => by rw [hf]; exact (y n).iso, fun n => (y n).ok⟩

lemma Reaches.seq {P : Price D.triCat} (dc : P.DirectComplete)
    [Stable (Scripts (P.Pres j))] (c : ScriptCone (P.Pres j) j)
    (adv : Reaches (C := R.triCat) (D := D.triCat) j.h p) :
    Reaches (C := (Scripts (P.Pres j)).triCat) (D := D.triCat) c.apex.h
      (fun X => ∀ n, p (X.1.ob n)) := by
  intro X
  obtain ⟨Y,f,h,k⟩ := adv.over X.1
  let S := P.Pres j
  let Z : (Scripts S).Obj := ⟨Y,h.pres dc X.2⟩
  have : (inputs S).h.Full := ((DG.seq ⤇ R).ι_qff S).full
  obtain ⟨g,e⟩ := (inputs S).h.map_surjective (X := X) (Y := Z) f
  refine ⟨_,g,Over.perform c ?_,k⟩
  rw [e]; exact h

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}

def Launch (j : Enh (cpx (Raw H v)) D) : Prop :=
  ∀ (w : Col → ℚ), H.st.F.supports w → Reaches (C := (cpx (Raw H v)).triCat)
    (D := D.triCat) j.h (HighCells w)

lemma Launch.advances {j : Enh (cpx (Raw H v)) D} (h : Launch j)
    {P : Price D.triCat} (dc : P.DirectComplete) : Advances P j :=
  fun c w hw => (h w hw).seq dc c

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
