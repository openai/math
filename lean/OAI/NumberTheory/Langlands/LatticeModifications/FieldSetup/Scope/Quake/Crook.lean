module

public import OAI.NumberTheory.Langlands.LatticeModifications.Swivel
import OAI.NumberTheory.Langlands.LatticeModifications.StepCost
import OAI.NumberTheory.Langlands.LatticeModifications.TrajResidue
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Twist

/-! # Last-to-first rotation on strings -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

open Coil Digit

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {q q' : l.Quake} {s t : Bool} {i : S.Leg}


local notation "L" => Coset S.n S.Emb (AinfC p) (FrameC p)

public def crook (l : S.Scope p) (k : ℤ) : L → L :=
  Coset.shiftMap (l.perm ^ k) (Witt.frob ^ k).toRingHom (turn p k).toRingHom
    (Witt.Frame.frob_zpow_algebraMap _)


public lemma crook_mk (l : S.Scope p) (k) (u) :
    crook l k (Coset.mk (AinfC p) u) =
      Coset.mk (AinfC p) (fun e => twist p k (u ((l.perm ^ k).symm e))) := by unfold crook; rfl

lemma crook_zero (l : S.Scope p) (x : L) : crook l 0 x = x := by
  obtain ⟨u,rfl⟩ := Coset.mk_surjective x
  simp only [crook_mk,zpow_zero,twist_zero]
  rfl

lemma crook_add (l : S.Scope p) (k j) (x : L) :
    crook l (k+j) x = crook l k (crook l j x) := by
  obtain ⟨u,rfl⟩ := Coset.mk_surjective x
  simp only [crook_mk,zpow_add,twist_add]
  rfl

lemma crook_one (q : l.Quake) (s) (x : L) :
    crook l 1 x = (q.tags s).twist x := by
  obtain ⟨u,rfl⟩ := Coset.mk_surjective x
  simp only [crook_mk,zpow_one,twist,turn_one]
  rfl

abbrev pos (q : l.Quake) (s) (i : S.Leg) := ((q.arr s).legEquiv.symm i).val

lemma pos_idx (q : l.Quake) (s) (i) : pos q s i = (q.shape.order s).idxOf i := by
  obtain ⟨j,rfl⟩ := (q.arr s).legEquiv.surjective i
  rw [pos, Equiv.symm_apply_apply]
  exact (List.Nodup.idxOf_getElem (q.shape.nodup s) _ _).symm

variable (hs : Rotate i q s q' t)

include hs

lemma end_i :
    pos q s i + 1 = (q.profile s).word.length := by
  obtain ⟨m,h,h'⟩ := hs.shape.order
  have hm : i ∉ m := by simpa [h'] using (List.nodup_cons.mp (h' ▸ q'.shape.nodup t)).1
  rw [pos_idx,h,List.idxOf_append,ite_eq_right hm]
  have hl : (q.profile s).word.length = (q.shape.order s).length :=
    Arrangement.length_profile _
  simp [hl,h]

lemma first_i : pos q' t i = 0 := by
  obtain ⟨m,-,h⟩ := hs.shape.order
  simp [pos_idx,h]

lemma pos_leg {j} (hj : j ≠ i) : pos q' t j = pos q s j + 1 := by
  obtain ⟨m,h,h'⟩ := hs.shape.order
  have hm : j ∈ m := by simpa [h,hj] using q.shape.mem s j
  simp [pos_idx,h,h',List.idxOf_append,hm,hj.symm]

variable {x : q.String s} {y : q'.String t} (hi : Rolls i x y)

include hi

lemma end_rolls : y.lat (Fin.last _) = inlet x i := by
  have e : y.lat 0 = (q.tags s).twist (inlet x i) := by
    rw [← hi.prev_i]
    exact congrArg _ (Fin.ext (first_i hs).symm)
  rw [y.start, ← crook_one, ← crook_one] at e
  have := congrArg (crook l (-1)) e
  simpa [← crook_add, crook_zero] using this


omit hi in
public lemma degree_rolls {x : q.Site s} {y : q'.Site t} (hr : Rolls i x.string y.string) :
    y.plate.degree = x.plate.degree + (q.shape.step i).charge := by
  rw [Site.plate_degree,Site.plate_degree]
  have h := cost_leg x.string ((q.arr s).legEquiv.symm i)
  rw [Equiv.apply_symm_apply, show Fin.succ _ = Fin.last _ from Fin.ext (end_i hs),
    eq_sub_iff_add_eq] at h
  unfold Tags.String.redDegree
  rw [end_rolls hs hr]
  exact h.symm

lemma also_inlet (j) :
    ∃ a, a.val = pos q s j + 1 ∧ y.lat a = inlet x j := by
  by_cases hj : j = i
  · subst j
    refine ⟨_, ?_, end_rolls hs hi⟩
    rw [Fin.val_last, end_i hs]
    change (q'.arr t).profile.word.length = (q.arr s).profile.word.length
    obtain ⟨m,h,h'⟩ := hs.shape.order
    rw [Arrangement.length_profile,Arrangement.length_profile]
    change (q'.shape.order t).length = (q.shape.order s).length
    simp [h,h']
  exact ⟨_,pos_leg hs hj,hi.prev_leg _ hj⟩

omit hs hi in
lemma inlet_at (i : S.Leg) {r u k a} (ha : Cursor.At (q.arr s) p r u k a) :
    ∃ k' j, Cursor.At (q.arr s) p r u k' ((q.arr s).legEquiv.symm j).castSucc := by
  induction a using Fin.lastCases with
  | cast j => exact ⟨k,(q.arr s).legEquiv j, by rw [Equiv.symm_apply_apply]; exact ha⟩
  | last =>
    have jl := ((q.arr s).legEquiv.symm i).isLt
    refine ⟨k-1,(q.arr s).legEquiv ⟨0,by omega⟩, fun j => ?_⟩
    rw [ha j, Equiv.symm_apply_apply]
    simp

omit hs hi in
lemma flight (x : q.String s) (k : ℤ) :
    crook l k (x.lat 0) = crook l (k+1) (x.lat (Fin.last _)) := by
  rw [crook_add,crook_one q s,← x.start]

omit hi in
lemma also_at {r r' u k a} (ha : Cursor.At (q.arr s) p r u k a)
    (he : ∀ j, r' j = r j - if j = i then logP p else 0)
    (h : a.val < (q.profile s).word.length)
    {b : (q'.profile t).Vertex} (hb : b.val = a.val + 1) :
    Cursor.At (q'.arr t) p r' u k b := by
  intro j₀
  obtain ⟨j,rfl⟩ := (q'.arr t).legEquiv.symm.surjective j₀
  rw [Equiv.apply_symm_apply]
  have hh : after p (r j) u = if pos q s j < a.val then k else k+1 := by
    simpa only [Equiv.apply_symm_apply] using ha ((q.arr s).legEquiv.symm j)
  change _ = if pos q' t j < b.val then _ else _
  rw [he,hb]
  split
  · subst j
    rw [first_i hs, ite_eq_left (Nat.zero_lt_succ _)]
    have := end_i hs
    rw [ite_eq_right (by omega)] at hh
    simpa [hh,sub_eq_add_neg] using after_turn p (r i) u (-1)
  · simp [pos_leg hs ‹j ≠ i›,hh]

public lemma rotate_at {r r' u k k' a b} (ha : Cursor.At (q.arr s) p r u k a)
    (hb : Cursor.At (q'.arr t) p r' u k' b)
    (he : ∀ j, r' j = r j - if j = i then logP p else 0) :
    crook l k (x.lat a) = crook l k' (y.lat b) := by
  obtain ⟨k₁,j,h₁⟩ := inlet_at i ha
  obtain ⟨b',hv,hb'⟩ := also_inlet hs hi j
  have h₂ := also_at hs h₁ he ((q.arr s).legEquiv.symm j).isLt hv
  rw [Cursor.At.eq_flight (fun k a => crook l k (x.lat a)) (flight x) ha h₁,
    Cursor.At.eq_flight (fun k b => crook l k (y.lat b)) (flight y) hb h₂, hb']

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
