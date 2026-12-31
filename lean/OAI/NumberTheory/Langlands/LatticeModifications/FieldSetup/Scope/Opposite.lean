module

public import OAI.NumberTheory.Langlands.Plumb
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.LatticeModifications.TrajResidue
import OAI.NumberTheory.Langlands.LatticeModifications.ShelfTrace

/-!
# Opposite sides and arbitrary presentation
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Fr MGL

variable {p : Nat.Primes} {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {s s' : Bool}

section

variable {a : S.QuakeShape} {X : l.Plate a s} {Y : l.Plate a s'}

local notation "c" s:arg d:arg u:arg => Cursor.main (QuakeShape.arr a s) p d u

lemma path_equiv [HaveRep] [HaveBridge] (he : toAuto X.h = toAuto Y.h)
    (hz : X.z = Y.z) (d : S.Dial)
    (hend : X.lat (Fin.last _) = Y.lat (Fin.last _))
    (hmain : ∀ u,
      X.lat (c s d u).2.1 = Y.lat (c s' d u).2.1 ∧
      X.lat (c s d u).2.2 = Y.lat (c s' d u).2.2)
    (haux : ∀ i, X.ap i = Y.ap i)
    (b j) :
    (X.path d b j).Fully (Y.path d b j) 1 := by
  intro D
  apply Plate.see_rebase he
  · simpa only [Plate.degree,vertexDeg_eq] using congrArg Coset.redDegree hend
  intro u _
  cases b with
  | none =>
    rw [Plate.mate_peel_main hz,Plate.mate_mainAt]
    constructor
    · exact Coset.Close.mate (congrArg (Coset.reduce _) (hmain (u+j)).1)
    · exact Coset.Close.mate (congrArg (Coset.reduce _) (hmain (u+j)).2)
  | some i =>
    rw [Plate.mate_peel_aux hz,Plate.mate_auxAt]
    intro _
    exact Coset.Close.mate (x := fun _ => X.aux i) (y := fun _ => Y.aux i)
      (congrArg (Coset.reduce _) (haux i)) ()

lemma prefix_mem {t u k i} (hi : Cursor.At (a.arr s) p t u k i) (x) :
    x ∈ (a.order s).take i.val ↔ after p (t x) u = k := by
  let A := a.arr s
  change x ∈ A.order.take _ ↔ _
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j,h,rfl⟩
    have hj := lt_min_iff.mp h
    let r : A.profile.Leg := ⟨j,by rw [A.length_profile]; exact hj.2⟩
    change after _ (t (A.legEquiv r)) u = _
    rw [hi r,ite_eq_left hj.1]
  · obtain ⟨r,rfl⟩ := A.legEquiv.surjective x
    rw [hi r]
    split
    · rename_i h
      exact fun _ => ⟨r.val,lt_min h (by rw [←A.length_profile];exact r.2),rfl⟩
    · omega

lemma prefix_perm {t u k i i'}
    (hi : Cursor.At (a.arr s) p t u k i)
    (hi' : Cursor.At (a.arr s') p t u k i') :
    ((a.order s).take i.val).Perm ((a.order s').take i'.val) :=
  (List.perm_ext_iff_of_nodup (a.nodup s).take (a.nodup s').take).mpr
    fun x => (prefix_mem hi x).trans (prefix_mem hi' x).symm

end

namespace Quake

variable [HaveRep] [HaveBridge] {q : l.Quake}

lemma path_repr {X : l.Plate q.shape s} {x : q.Site s}
    (hx : q.Presents X x.string) (hh : toAuto X.h = x.label) (d b j) :
    (X.path d b j).Fully (x.path d b j) 1 := by
  have hy : q.Presents x.plate x.string := q.presents_plate ..
  have hv i : X.lat i = x.plate.lat i := (hx.vertex i).trans (hy.vertex i).symm
  exact path_equiv (hh.trans x.toAuto_base.symm)
    (funext hx.z) d (hv _) (fun _ => ⟨hv _,hv _⟩)
    (fun i => (hx.aux i).trans (hy.aux i).symm) b j

lemma path_wall (x : q.Pair) {d} (hd : ∀ s, Cursor.Ready (q.arr s) p d) (s s' b j) :
    ((x.site s).path d b j).Fully ((x.site s').path d b j) 1 := by
  suffices h : ((x.site false).path d b j).Fully ((x.site true).path d b j) 1 by
    cases s <;> cases s'
    · exact .refl _
    · exact h
    · simpa using h.symm
    · exact .refl _
  have hx (s) : q.Presents (x.site s).plate (x.string s) := q.presents_plate ..
  let a := q.shape
  have hv i i' (hi : ((a.order false).take i.val).Perm ((a.order true).take i'.val)) :
      (x.site false).plate.lat i = (x.site true).plate.lat i' :=
    ((hx _).vertex i).trans ((x.compat.2 i i' hi).trans ((hx _).vertex i').symm)

  apply path_equiv (X := (x.site false).plate) (Y := (x.site true).plate) rfl rfl d
  · apply hv
    have e s : (a.order s).take (a.profile s).word.length = a.order s := by
      change (a.arr s).order.take (a.arr s).profile.word.length = _
      rw [Arrangement.length_profile,List.take_length]
    rw [Fin.val_last,Fin.val_last,e,e]
    exact (List.perm_ext_iff_of_nodup (a.nodup _) (a.nodup _)).mpr fun _ =>
      iff_of_true (a.mem _ _) (a.mem _ _)
  · intro u
    have h := (hd false).read u
    have h' := (hd true).read u
    exact ⟨hv _ _ (prefix_perm h.std h'.std), hv _ _ (prefix_perm h.dual h'.dual)⟩
  · exact fun i => ((hx _).aux i).trans ((x.compat.1 i).trans ((hx _).aux i).symm)

end Quake
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
