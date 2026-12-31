module

public import OAI.NumberTheory.Langlands.Probe.StepsAPI
public import OAI.NumberTheory.Langlands.Cube.Ribbon
public import OAI.NumberTheory.Langlands.Probe.Root
public import OAI.NumberTheory.Langlands.Probe.Shape
import OAI.NumberTheory.Langlands.DG.TwHull
import Mathlib.Tactic.Module
import Mathlib.CategoryTheory.Linear.FunctorCategory
public import OAI.NumberTheory.Langlands.Probe.SectCube
public import OAI.NumberTheory.Langlands.Cube.Triangle
public import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Vanishing of section cubes
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe.SectCube
open _root_.CategoryTheory Limits DG Cube Line

variable {ι G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {d : ι → ℕ} {n : ℕ} {T : DGCat}

section
variable (w : Fin (n+1) → Sect G d) (x : ι → G) (i : Fin (n+1))

lemma face_eq (b) :
    faceF i b ⋙ cube w x =
      cube (w ∘ i.succAbove) (if b then x + (w i).deg else x) := by
  apply Line.functor_ext
  · intro s
    rw [Functor.comp_obj,cube_obj,cube_obj]
    exact congrArg _ (level_face ..)
  intro s t f
  erw [Functor.comp_map,poly_cube,poly_cube]
  simp [faceF, span_face]

private lemma trans_heq {B : Type} [Category B]
    {F F' H H' : B ⥤ Line G d} {f : F ⟶ H} {g : F' ⟶ H'}
    (a : F = F') (b : H = H') (p : ∀ i, poly (f.app i) = poly (g.app i)) :
    f ≍ g := by
  subst F'; subst H'
  exact heq_of_eq (NatTrans.ext (funext fun i => poly_injective (p i)))

lemma step_link :
    Functor.whiskerRight (link i) (cube w x) ≍
      step (x := x) (y := x + (w i).deg) (w ∘ i.succAbove) (w i) (by simp) := by
  refine trans_heq (face_eq w x i false) (face_eq w x i true) ?_
  intro j
  erw [Functor.whiskerRight_app, poly_cube,poly_step]
  simp [faceF,span_face]

end

variable (F : Enh (cpx (Line G d)) T)


abbrev scatter (n) := Cube.totFunctor n _ ⋙ F.h

/-- Every translated cube vanishes. -/
def Spray (w : Fin n → Sect G d) :=
  ∀ x, IsZero ((scatter F n).obj (cube w x))

/-- Inverting a step on translated faces. -/
def Inverts (u : Fin n → Sect G d) (s : Sect G d) :=
  ∀ {x y} (e : y - x = s.deg), IsIso ((scatter F n).map (step u s e))

variable [Stable T]

omit [Stable T] in
private lemma iso_map_congr {B : Type} [Category B] (D : B ⥤ T.Obj)
    {a b c d : B} {f : a ⟶ b} {g : c ⟶ d} (x : a = c) (y : b = d) (h : f ≍ g) :
    IsIso (D.map f) ↔ IsIso (D.map g) := by subst c; subst d; rw [eq_of_heq h]

lemma step_iff (w : Fin (n+1) → Sect G d) (x : ι → G) (i) :
    IsZero ((scatter F _).obj (cube w x)) ↔
    IsIso ((scatter F n).map (step (x := x) (y := x + (w i).deg)
      (w ∘ i.succAbove) (w i) (by simp))) :=
  (F.exact (Cube.tri i (cube w x)).choose_spec).iso₁_iff.symm.trans
    (iso_map_congr (scatter F n) (face_eq w x i false) (face_eq w x i true) (step_link ..))


lemma spray_iff (w : Fin (n+1) → Sect G d) (i) :
    Spray F w ↔ Inverts F (w ∘ i.succAbove) (w i) := by
  constructor
  · intro h x y e
    obtain rfl : y = x + (w i).deg := sub_eq_iff_eq_add'.mp e
    exact (step_iff F w _ i).mp (h x)
  · exact fun h x => (step_iff F w x i).mpr (h _)

variable {F}

lemma spray_more {w : Fin (n+1) → Sect G d} (i : Fin (n+1)) (h : Spray F (w ∘ i.succAbove)) :
    Spray F w :=
  (spray_iff F w i).mpr (fun {_ _} _ => (h _).isIso (h _) _)

omit [Stable T] in
lemma Inverts.mul {u} {s t} (a : Inverts F (n := n) u s) (b : Inverts F u t) :
    Inverts F u (s * t) := by
  intro x z e
  have p : x + s.deg - x = s.deg := by simp
  have q : z - (x + s.deg) = t.deg := by rw [← sub_sub,e,Sect.deg_mul]; simp
  rw [← step_comp u s t p q e,Functor.map_comp]
  have := a p
  have := b q
  infer_instance


omit [Stable T] in
lemma inverts_one (u) : Inverts F (n := n) u 1 := by
  intro x y e
  obtain rfl : y = x := sub_eq_zero.mp e
  rw [step_one,CategoryTheory.Functor.map_id]
  infer_instance

lemma spray_closure (s : Fin (n+1) → Set (Sect G d))
    (h : ∀ u, (∀ i, u i ∈ s i) → Spray F u)
    (w) (mem : ∀ i, w i ∈ Submonoid.closure (s i)) : Spray F w := by
  classical
  suffices ∀ J : Finset (Fin (n+1)), ∀ v, (∀ i, v i ∈ Submonoid.closure (s i)) →
      (∀ i ∉ J, v i ∈ s i) → Spray F v from this .univ w mem (by simp)
  intro J
  induction J using Finset.induction_on with
  | empty => exact fun v _ hv => h _ (by simpa using hv)
  | @insert i J _ ih =>
    intro v c b
    let M : Submonoid (Sect G d) := {
      carrier := {a | Inverts F (v ∘ i.succAbove) a}
      one_mem' := inverts_one _
      mul_mem' := fun p q => Inverts.mul p q }
    have incl : s i ⊆ M := by
      intro a ha
      let t := Function.update v i a
      have e : t i = a := Function.update_self ..
      have same : t ∘ i.succAbove = v ∘ i.succAbove :=
        funext (fun j => Function.update_of_ne (Fin.succAbove_ne i j) _ _)
      change Inverts _ _ _
      rw [← same, ← e, ← spray_iff]

      refine ih t (fun j => ?_) (fun j n => ?_)
      · obtain rfl|n := eq_or_ne j i
        · rw [e]; exact Submonoid.subset_closure ha
        · simpa [t,n] using c j
      · obtain rfl|k := eq_or_ne j i
        · rwa [e]
        · simpa [t,k] using b j (by simp [k,n])
    exact (spray_iff F v i).mpr ((Submonoid.closure_le.mpr incl) (c i))

lemma const_zero (F : Enh (cpx (Line G d)) T) (r : Line G d) :
    IsZero ((scatter F 1).obj ((Functor.const _).obj r)) := by
  obtain ⟨g,h⟩ := Cube.tri (0 : Fin 1) ((Functor.const _).obj r)
  apply (F.exact h).iso₁_iff.mp
  change IsIso ((scatter F _).map (𝟙 ((Functor.const _).obj r)))
  infer_instance

lemma self_step_zero (F : Enh (cpx (Line G d)) T) (u : Fin 1 → Sect G d)
    {x y} (e : y - x = (u 0).deg) :
    (scatter F 1).map (step u (u 0) e) = 0 := by
  have eq : (cube u x).obj ⊤ = (cube u y).obj ⊥ := by
    obtain rfl : y = x + (u 0).deg := sub_eq_iff_eq_add'.mp e
    simp [cube_obj,level,span]
  let mid := (Functor.const (Vtx 1)).obj ((cube u x).obj ⊤)
  have top (s : Vtx 1) : s ⟶ ⊤ := fun _ => homOfLE (by simp)
  have bot (s : Vtx 1) : ⊥ ⟶ s := fun _ => homOfLE (by simp)
  let p : cube u x ⟶ mid := {
    app s := (cube u x).map (top s)
    naturality s t f := by
      change (cube u x).map f ≫ (cube u x).map (top t) = (cube u x).map (top s) ≫ 𝟙 _
      rw [Category.comp_id, ← Functor.map_comp]; rfl }
  let q : mid ⟶ cube u y := {
    app s := eqToHom eq ≫ (cube u y).map (bot s)
    naturality s t f := by simp [mid,← CategoryTheory.Functor.map_comp]; rfl }

  have decomp : step u (u 0) e = p ≫ q := by
    ext s
    apply poly_injective
    simp [p,q,span]
    erw [poly_cube]
    simp [span]
    cases hs : s 0 <;> simp
  rw [decomp, (scatter F 1).map_comp,(const_zero F _).eq_of_src ((scatter F 1).map q) 0, comp_zero]


lemma Inverts.shear (u : Fin 1 → Sect G d) {a b : Sect G d}
    (h : Inverts F u a) (r s : ℚ) (hr : r ≠ 0) (e : (u 0).deg = b.deg)
    (ea : a.deg = b.deg)
    (eq : b.code = r • a.code + s • (u 0).code) :
    Inverts F u b := by
  intro x y eb
  have p := eb.trans ea.symm
  have q := eb.trans e.symm
  have split : step u b eb = r • step u a p + s • step u (u 0) q := by
    ext
    exact poly_injective (by simp [eq])
  have := h p
  rw [split,Functor.map_add,Functor.map_smul,Functor.map_smul,self_step_zero,smul_zero,add_zero]
  refine ⟨⟨r⁻¹ • inv ((scatter F 1).map (step u a p)),?_,?_⟩⟩
  · rw [Linear.smul_comp,Linear.comp_smul,smul_smul,mul_inv_cancel₀ hr]
    simp
  · rw [Linear.smul_comp,Linear.comp_smul,smul_smul,inv_mul_cancel₀ hr]
    simp


lemma spray_pair (R : Sect G d → Sect G d → Prop)
    (symm : ∀ a b, R a b → R b a)
    (pair : ∀ v : Fin 2 → Sect G d, R (v 0) (v 1) → Spray F v)
    {w : Fin n → Sect G d} {i j : Fin n} (ne : i ≠ j) (ok : R (w i) (w j)) :
    Spray F w := by
  match n with
  | 0 => exact Fin.elim0 i
  | 1 => exact (ne (Subsingleton.elim ..)).elim
  | n+2 =>
    induction n with
    | zero =>
      apply pair
      fin_cases i <;> fin_cases j
      · exact (ne rfl).elim
      · exact ok
      · exact symm _ _ ok
      · exact (ne rfl).elim
    | succ n ih =>
      have p : ({i,j} : Finset _).card < (Finset.univ (α := Fin (n+1+2))).card := by simp [ne]
      obtain ⟨k,_,q⟩ := Finset.exists_mem_notMem_of_card_lt_card p
      simp at q
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm q.1)
      obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm q.2)
      exact spray_more k (ih _ i j (ne ∘ congrArg _) ok)

end OAI.NumberTheory.Langlands.Probe.SectCube

namespace OAI.NumberTheory.Langlands.Probe
open SectCube _root_.CategoryTheory Limits DG

variable {T : DGCat} [Stable T]

lemma spray_coord {ι : Type} (d : ι → ℕ)
    (F : Enh (cpx (Line ℤ d)) T) (i : ι)
    (one : ∀ x, IsZero (F.ob (ks d x i zero_le_one)))
    (w : Fin (d i+1) → Sect ℤ d) (hw : ∀ j, ∃ (h : ℤ) (hh : 0 ≤ h), w j = coord d i hh j) :
    Spray F w := by
  refine spray_closure (fun j => {coord d i zero_le_one j}) ?_ w ?_
  · intro u hu
    obtain rfl : u = coord d i zero_le_one := funext hu
    intro y
    change IsZero (F.ob (Cube.tot _))
    rw [cube_coord]
    exact one y
  · intro j
    obtain ⟨h,hh,e⟩ := hw j
    rw [e]
    clear e
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hh
    induction n with
    | zero => simp
    | succ n ih =>
      have z : 0 ≤ (n : ℤ) := by omega
      erw [coord_add d i z zero_le_one]
      exact Submonoid.mul_mem _ (ih z) (Submonoid.subset_closure (Set.mem_singleton _))

lemma kill_int {ι : Type} (d : ι → ℕ)
    (F : Enh (cpx (Line ℤ d)) T) (i : ι)
    (one : ∀ x, IsZero (F.ob (ks d x i zero_le_one)))
    {h : ℤ} (hh : 0 ≤ h) (x) :
    IsZero (F.ob (ks d x i hh)) := by
  rw [ks,← cube_coord]
  exact spray_coord d F i one _ (fun _ => ⟨_,hh,rfl⟩) x

namespace Root
variable {d : ℕ} (f : Diag (shape ℤ (dims d)) T)

abbrev F := (spec ℤ (dims d)).under f

omit [Stable T] in
lemma spray_X (i) : Spray (F f) (X i) := by
  intro x
  unfold X
  rw [cube_coord]
  exact kills f _ i zero_le_one


lemma spray_form (i : Fin d) (r s : ℚ) (ne : r ≠ s)
    (v : Fin 2 → S d) (l : v 0 = form i r) (p : v 1 = form i s) :
    Spray (F f) v := by
  let w := Function.update (X i) 0 (form i r)
  let left := Fin.succAbove (1 : Fin 2)
  let right := Fin.succAbove (0 : Fin 2)
  have wl : w 0 = form i r := Function.update_self ..
  have wr : w 1 = X i 1 := Function.update_of_ne (by decide) _ _
  have a : w ∘ right = X i ∘ right := by ext1 j; fin_cases j; exact wr
  have b : v ∘ left = w ∘ left := by ext1 j; fin_cases j; exact l.trans wl.symm
  have m : Spray (F f) w := by
    rw [spray_iff _ _ 0,a,wl]
    refine Inverts.shear _ ((spray_iff _ _ 0).mp (spray_X f i)) 1 r one_ne_zero
      (by simp) (by simp) ?_
    rw [one_smul]
    rfl
  have h : Inverts _ _ _ := (spray_iff _ _ 1).mp m
  rw [wr] at h
  rw [spray_iff _ _ 1,b,p]
  have e : (w ∘ left) 0 = form i r := wl
  refine fun {_ _} => Inverts.shear (b := form i s) _ h (s-r) 1 (sub_ne_zero.mpr ne.symm) (by rw [e]; simp) (by simp) ?_
  rw [one_smul,e]
  simp only [form]
  module


lemma spray_sections : Spray (F f) (sections d) := by
  refine spray_closure (fun j => Set.range (fun i => form i j.val)) ?_ _ ?_
  · intro u hu
    choose idx eq using hu
    obtain ⟨j,k,e,ne⟩ : ∃ j k, idx j = idx k ∧ j ≠ k := by
      by_contra! hn
      have := Fintype.card_le_of_injective idx (fun _ _ => hn _ _)
      simp at this
    let R (a b : S d) :=
      ∃ i r s, r ≠ s ∧ a = form i r ∧ b = form i s
    refine spray_pair R ?_ ?_ ne ⟨idx j,j.val,k.val,?_,(eq j).symm,by rw [e]; exact (eq k).symm⟩
    · rintro a b ⟨i,r,s,w,l,h⟩
      exact ⟨i,s,r,w.symm,h,l⟩
    · rintro v ⟨i,r,s,w,l,h⟩
      exact spray_form f i r s w v l h
    · exact fun h => ne (Fin.ext (Nat.cast_injective h))
  · exact fun _ => Submonoid.prod_mem _ fun _ _ => Submonoid.subset_closure (Set.mem_range_self _)


lemma respects (z) (hz : (spec ℤ (one d)).rel z) :
    IsZero (f.ob ((cpx.map (line d)).obj z)) := by
  obtain ⟨x,⟨⟩,_,hh,rfl⟩ := hz
  refine kill_int (one d) ((F f).comp (cpx.map (line d)).enh) () (fun y => ?_) hh x
  change IsZero ((F f).ob ((cpx.map (line d)).obj (ks _ y () zero_le_one)))
  rw [ks,Cube.map_tot,line_cube]
  exact spray_sections f _

lemma admits : (spec ℤ (one d)).Admits (spec ℤ (dims d)) (line d) := by
  intro D f z hz
  have t := respects (((tw.ι D).post _).obj f) z hz
  have := (tw.ι_qff D).faithful
  exact (IsZero.iff_id_eq_zero _).mpr ((tw.ι D).h.map_injective (t.eq_of_src _ _))

end Root
end OAI.NumberTheory.Langlands.Probe

namespace OAI.NumberTheory.Langlands.Cube

open _root_.CategoryTheory Limits

private def lft : Vtx 2 := fun i => i == 0
private def rgt : Vtx 2 := fun i => i == 1

private lemma square_ext {C : TriCat} {X : Vtx 2 ⥤ C}
    (h : Resolved X) : C.ext (X.obj ⊥) (X.obj lft ⊞ X.obj rgt) (X.obj ⊤) := by
  classical
  obtain ⟨L,a,b,d,one,zero,total,_,R,hR⟩ := h
  have e := (R.tri 1).ext.of_iso ((R.tri 0).ext.iso₂ R.zero).some.symm (.refl _)
    ((R.tri 2).ext.iso₁ (hR _ (by decide))).some
  let s : Layer 2 0 := ⟨⊥,by simp [level]⟩
  let t : Layer 2 2 := ⟨⊤,by simp [level]⟩
  let u : Layer 2 1 := ⟨lft,by simp [level,lft]⟩
  let v : Layer 2 1 := ⟨rgt,by simp [level,rgt]⟩
  have hs : Finset.univ = {s} := by decide +revert
  have ht : Finset.univ = {t} := by decide +revert
  have huv : Finset.univ = {u,v} := by decide +revert
  have n : u ≠ v := by decide +revert

  have pair : Nonempty (L 1 ≅ X.obj u ⊞ X.obj v) := by
    refine ⟨⟨biprod.lift (b _ u) (b _ v),biprod.desc (a _ u) (a _ v),?_,?_⟩⟩
    · simpa [biprod.lift_desc,huv,n] using total 1
    · ext <;> simp [one,zero,n,n.symm]
  exact e.of_iso
    ⟨b _ s,a _ s,by simpa [hs] using total 0,one _ _⟩
    pair.some
    ⟨b _ t,a _ t,by simpa [ht] using total 2,one _ _⟩

end OAI.NumberTheory.Langlands.Cube

namespace OAI.NumberTheory.Langlands.Probe

open SectCube _root_.CategoryTheory Limits DG

lemma rectangleAPI : RectangleAPI where
  law := by
    intro ι T _ X a i x y z t hy hz e
    let d : ι → ℕ := fun _ => 1
    let F := (spec ℤ d).under X
    let u := reseat a i x
    let w : Fin 2 → Sect ℤ d := fun j =>
      if j = 0 then coord d i (sub_nonneg.mpr hy) j else coord d i (sub_nonneg.mpr hz) j
    have spray := spray_coord d F i (fun _ => kills X ..) w
      (fun j => by unfold w; split <;> exact ⟨_,by omega,rfl⟩)

    have h := Cube.square_ext (Cube.resolved_of_zero (D := T.triCat)
      (SectCube.cube w u) F.h F.exact (spray u))
    have bip (C : TriCat) : HasBinaryBiproducts C := by infer_instance
    let := bip T.triCat
    let c : _ → T.triCat := cell X
    change T.triCat.ext (c (level w u ⊥))
      (c (level w u Cube.lft) ⊞ c (level w u Cube.rgt))
      (c (level w u ⊤)) at h
    have key (v) : reseat a i v = u + axis i (v-x) := by
      funext j
      obtain rfl|n := eq_or_ne j i
      · simp [u]
      · simp [u,n]
    have k : axis i (t-x) = axis i (y-x) + axis i (z-x) := by
      rw [← map_add]
      congr 1
      omega
    change T.triCat.ext (c _) (c _ ⊞ c _) (c _)
    simpa [level,SectCube.span,Fin.prod_univ_two,Cube.lft,Cube.rgt,w,key,k] using h

lemma seedAPI : Root.SeedAPI where
  accepts _ := Root.admits

end OAI.NumberTheory.Langlands.Probe
