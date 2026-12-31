module

public import OAI.NumberTheory.Langlands.Probe.Orchid
public import OAI.NumberTheory.Langlands.TriCat.TriShift
import OAI.NumberTheory.Langlands.Probe.Resolved

/-!
# Cofree lines on integral probes

The cofree line at y is just a certain free line. This follows from Koszul
and box generation. Thus pricing bounds can use *cofree* peeling on a box,
avoiding any suspension toll in passing from pointwise Low to global Low.
This file is purely categorical.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Pure
open _root_.CategoryTheory Limits DG
universe u

open Cube in
private lemma ends {C : TriCat} {n : ℕ} {Y : Vtx (n+1) ⥤ C}
    (h : Resolved Y)
    (z : ∀ w, 1 ≤ level w → level w ≤ n → IsZero (Y.obj w)) :
    Nonempty (C.shift (Y.obj ⊥) n ≅ Y.obj ⊤) := by
  obtain ⟨L,inc,out,d,diag,_,total,_,R,tail⟩ := h
  have tip (k : ℕ) (t : Layer (n+1) k) (s : ∀ u : Layer (n+1) k, u = t) :
      Nonempty (Y.obj t ≅ L k) :=
    ⟨inc k t,out k t,diag ..,(Finset.sum_eq_single t (fun u _ ne => (ne (s u)).elim)
      (fun q => (q (Finset.mem_univ _)).elim)).symm.trans (total k)⟩
  let b : Layer (n+1) 0 := ⟨⊥, by simp [level]⟩
  let e : Layer (n+1) (n+1) := ⟨⊤, by simp [level]⟩
  obtain ⟨eb⟩ := tip 0 b fun u => by
    symm; refine Subtype.ext (eq_of_codim bot_le ?_)
    have := level_add_codim u.1
    have := level_add_codim b.1
    omega
  obtain ⟨ee⟩ := tip _ e fun u => by
    refine Subtype.ext (eq_of_codim le_top ?_)
    have := level_add_codim u.1
    have := level_add_codim e.1
    omega
  have step (k : ℕ) (hk : k ≤ n) :
      Nonempty (C.shift (Y.obj ⊥) k ≅ R.Z (k+1)) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero,C.shift_zero]
      exact ⟨eb ≪≫ ((R.tri 0).ext.iso₂ R.zero).some⟩
    | succ k ih =>
      rw [Nat.cast_succ]
      refine ((C.susp_shift ..).iso_iff ((R.tri (k+1)).ext.susp ?_)).mp (ih (by omega))
      rw [IsZero.iff_id_eq_zero, ←total]
      refine Finset.sum_eq_zero fun w _ => ?_
      have zw := z w (by omega) (by omega)
      rw [zw.eq_of_tgt (out ..) 0, zero_comp]
  exact ⟨(step n le_rfl).some ≪≫
    ((R.tri _).ext.iso₁ (tail _ (by omega))).some ≪≫ ee.symm⟩

variable {ι : Type} {d : ι → ℕ} {T : DGCat.{u}} [Stable T]
    {Y : (cat ℤ d T).Obj}

open Cube in
private lemma koszul_step (x) (i : ι)
    (h : ∀ k, 1 ≤ k → k ≤ (d i : ℤ) → IsZero (cell Y (x + axis i k))) :
    Nonempty (T.triCat.shift (cell Y x) (d i) ≅ cell Y (x + axis i ((d i:ℤ)+1))) := by
  have step := ends (resolved Y x i zero_le_one) (fun w lo up => by
    change IsZero (cell Y (Koszul.level d x i 1 w))
    rw [Koszul.level_eq,nsmul_eq_mul,mul_one]
    exact h _ (by omega) (by omega))
  change Nonempty (T.triCat.shift (cell Y (Koszul.level d x i 1 ⊥)) _ ≅
    cell Y (Koszul.level d x i 1 ⊤)) at step
  simpa [Koszul.level_eq,level] using step

/-- Right address of a cofree line. -/
def loft (d : ι → ℕ) (y : ι → ℤ) : ι → ℤ := fun i => y i + d i + 1

variable [Fintype ι] [OrchidAPI.{u}] {A : T.Obj}
    {y} {η : A ⟶ cell Y (loft d y)}

omit [OrchidAPI] in
private lemma zero_shift {C : TriCat} (X : C) (n : ℤ) :
    IsZero (C.shift X n) ↔ IsZero X :=
  TriCat.shift_ind (p := fun k => IsZero (C.shift X k) ↔ _) (by rw [C.shift_zero])
    (fun k => by rw [(C.susp_shift X k).isZero_iff]) n

private lemma dead (o : Orchid η) (x : ι → ℤ) (le : y ≤ x)
    (j : ι) (lo : y j < x j) (up : x j < loft d y j) : IsZero (cell Y x) := by
  classical
  suffices ∀ s : Finset ι, (∀ i, x i = y i → i ∈ s) → IsZero (cell Y x) from
    this Finset.univ (fun i _ => Finset.mem_univ _)
  intro s
  induction s using Finset.induction_on generalizing x with
  | empty =>
    intro hs
    apply o.zero _ (fun h => up.not_ge (h j))
    intro i
    unfold loft
    have : x i ≠ y i := fun e => Finset.notMem_empty i (hs _ e)
    have hii : y i ≤ x i := le i
    omega
  | @insert i s _ ih =>
    intro hs
    by_cases e : x i ≠ y i
    · exact ih x le lo up fun a t =>
        (Finset.mem_insert.mp (hs _ t)).resolve_left (by rintro rfl; contradiction)
    push Not at e
    have n : j ≠ i := by rintro rfl; omega
    have z (k : ℤ) (hk : 0 < k) : IsZero (cell Y (x + axis i k)) := by
      refine ih _ (fun a => ?_) (by simpa [axis_away n]) (by simpa [axis_away n])
        (fun a eq => ?_)
      · obtain rfl|ne := eq_or_ne a i
        · simp only [Pi.add_apply, axis_here]; omega
        · simpa [axis_away ne] using le a
      · obtain rfl|ne := eq_or_ne a i
        · simp only [Pi.add_apply, axis_here] at eq; omega
        · exact (Finset.mem_insert.mp (hs _ (by simpa [axis_away ne] using eq))).resolve_left ne
    exact (zero_shift ..).mp ((z _ (by positivity)).of_iso
      (koszul_step x i (fun k pk _ => z k (by omega))).some)

private lemma dead_box (o : Orchid η) (x) (hx : x ∈ box d y) (n : x ≠ y) :
    IsZero (cell Y x) := by
  obtain ⟨j,ne⟩ := Function.ne_iff.mp n
  exact dead o x (fun i => (hx i).1) j ((hx j).1.lt_of_ne ne.symm)
    (lt_of_le_of_lt (hx j).2 (by unfold loft; omega))

lemma floor_iso (o : Orchid η) :
    Nonempty (T.triCat.shift (cell Y y) ((∑ i, d i : ℕ) : ℤ) ≅ A) := by
  classical
  let v (s : Finset ι) (i) := if i ∈ s then loft d y i else y i
  suffices ∀ s, Nonempty (T.triCat.shift (cell Y y) ((∑ i ∈ s, d i : ℕ) : ℤ) ≅
      cell Y (v s)) by
    obtain ⟨e⟩ := this Finset.univ
    rw [show v Finset.univ = loft d y by ext; simp [v]] at e
    have := o.iso
    exact ⟨e ≪≫ (asIso η).symm⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa [T.triCat.shift_zero,v] using Nonempty.intro (Iso.refl (cell Y y))
  | @insert i s hi ih =>
    have upd : v (insert i s) = v s + axis i ((d i : ℤ) + 1) := by
      ext j
      obtain rfl|n := eq_or_ne j i
      · simp [v,hi,loft,add_assoc]
      · simp [v,n,axis_away n]
    rw [upd,Finset.sum_insert hi,add_comm (d i),Nat.cast_add]
    refine ⟨(T.triCat.shift_add ..).some ≪≫
      (TriCat.shift_iso ih.some _).some ≪≫ (koszul_step _ _ ?_).some⟩
    intro k lo up
    apply dead o _ (fun j => ?_) i
    · simp [v,hi]; omega
    · simp only [Pi.add_apply,v,ite_eq_right hi,loft,axis_here]; omega
    · obtain rfl|n := eq_or_ne j i
      · simp [v,hi]; omega
      · simp [axis_away n,v,loft]; split <;> omega

private lemma orth (o : Orchid η) (X : (cat ℤ d T).Obj)
    (hx : IsZero (cell X y)) (f : X ⟶ Y) : f = 0 := by
  revert X
  refine box_peel y (fun X => IsZero (cell X y) → ∀ f : X ⟶ Y, f = 0)
    (fun _ z _ _ => z.eq_of_src ..) ?_
  intro X x hx L i l Z t ih z
  apply t.left
  · intro g
    apply (l Y).1
    obtain rfl|n := eq_or_ne x y
    · exact z.eq_of_src ..
    · exact (dead_box o x hx n).eq_of_tgt ..
  · apply ih
    have deadL : IsZero (cell L y) := by
      obtain rfl|n := eq_or_ne x y
      · have := l.iso; exact z.of_iso (asIso i).symm
      · exact l.zero (fun j => (hx j).2)
          (fun a => n (a.antisymm fun j => (hx j).1))
    exact z.of_iso (((t.map (sees_exact y)).iso₂ deadL).some.symm)

lemma cofree (o : Orchid η) (X : (cat ℤ d T).Obj) :
    Function.Bijective ((see y).map : (X ⟶ Y) → _) := by
  obtain ⟨L,i,f,l,p,e⟩ := peel X y
  have read (g : X ⟶ Y) : i ≫ (see y).map (f ≫ g) = (see y).map g := by
    rw [Functor.map_comp, ← Category.assoc,p,Category.id_comp]
  constructor
  · intro g g' eq
    obtain ⟨Z,_,t⟩ := (cat ℤ d T).triCat.cone f
    apply t.desc_ext (orth o Z ((sees_exact y t).iso₁_iff.mp e))
    exact (l Y).1 ((read g).trans (eq.trans (read g').symm))
  · intro g
    obtain ⟨h,r⟩ := (l Y).2 g
    obtain ⟨Z,j,t⟩ := (cat ℤ d T).triCat.fiber f
    obtain ⟨k,rfl⟩ := t.desc (orth o Z ((sees_exact y t).iso₂_iff.mp e) (j ≫ h))
    exact ⟨k,(read k).symm.trans r⟩

lemma cofree_shadow (o : Orchid η) (u) (h : ∀ i, u i ≤ y i + d i)
    (B : T.Obj) (n : u ≤ y → ∀ g : B ⟶ cell Y y, g = 0) (g : B ⟶ cell Y u) :
    g = 0 := by
  obtain ⟨L,i,l⟩ := (garden d T).some u B
  obtain ⟨f,rfl⟩ := (l Y).2 g
  have : f = 0 := by
    apply (cofree o L).1
    apply (l.petals h).ext
    intro m
    exact (n m.le _).trans (n m.le _).symm
  dsimp only
  rw [this,(sees_exact u).map_zero,comp_zero]

/-- Remove a cofree line. -/
lemma copeel (X : (cat ℤ d T).Obj) (y) :
    ∃ (L : (cat ℤ d T).Obj)
      (i : T.triCat.shift (cell X y) ((∑ j, d j : ℕ) : ℤ) ⟶ cell L (loft d y))
      (f : X ⟶ L), Orchid i ∧ IsIso ((see y).map f) := by
  obtain ⟨L,i,o⟩ := (garden d T).some (loft d y)
    (T.triCat.shift (cell X y) ((∑ j, d j : ℕ) : ℤ))
  have deshift (n : ℤ) : Nonempty (T.triCat.shift (cell L y) n ≅
      T.triCat.shift (cell X y) n) ↔ Nonempty (cell L y ≅ cell X y) := by
    induction n using TriCat.shift_ind
    · rw [T.triCat.shift_zero,T.triCat.shift_zero]
    · rename_i n
      rw [(T.triCat.susp_shift _ n).iso_iff (T.triCat.susp_shift _ n)]
  obtain ⟨e⟩ := (deshift _).mp (floor_iso o)
  obtain ⟨f,q⟩ := (cofree o X).2 e.inv
  exact ⟨L,i,f,o,by rw [q]; infer_instance⟩

/-- Dually to `box_peel`, peel from the right. -/
lemma co_box_peel (a)
    (P : (cat ℤ d T).Obj → Prop) (zero : ∀ Y, IsZero Y → P Y)
    (step : ∀ X, ∀ y ∈ box d a, ∀ {L : (cat ℤ d T).Obj}
      {i : T.triCat.shift (cell X y) ((∑ j, d j : ℕ) : ℤ) ⟶ cell L (loft d y)},
      Orchid i → Nonempty (cell X y ≅ cell L y) →
      ∀ Z, (cat ℤ d T).triCat.ext Z X L → P Z → P X) :
    ∀ X, P X := by
  let r (u : ι → ℤ) := fun j => a j + a j + (d j : ℤ) - u j
  have stay {u} (h : u ∈ box d a) : r u ∈ box d a := by
    intro j; unfold r; have := h j; omega
  apply box_sweep a (fun u X => IsZero (cell X (r u)))
  · intro X hx
    refine zero X (box_detects a (fun u hu => ?_))
    have e : r (r u) = u := by ext; unfold r; omega
    simpa only [e] using hx _ (stay hu)
  intro X u hu
  obtain ⟨L,i,f,o,e⟩ := copeel X (r u)
  obtain ⟨Z,g,t⟩ := (cat ℤ d T).triCat.fiber f
  refine ⟨Z,(sees_exact _ t).iso₂_iff.mp e,fun v hv n z => ?_,
    step X _ (stay hu) o ⟨asIso ((see _).map f)⟩ Z t.ext⟩
  have zl : IsZero (cell L (r v)) := by
    rw [IsZero.iff_id_eq_zero]
    apply cofree_shadow o _ (in_bounds (stay hv) (stay hu))
    intro h
    exact (n (fun j => (sub_le_sub_iff_left _).mp (h j))).elim
  exact (sees_exact _ t).iso₂_iff.mp (z.isIso zl _)

end OAI.NumberTheory.Langlands.Probe.Pure
