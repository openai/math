/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Leakage
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.RankCircuits.NSA.Step
public import OAI.NumberTheory.RankCircuits.Tally.NSA

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.MW.Stencil

open Growth NSA HX HX.Obj Tally

set_option synthInstance.maxSize 4096
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

/-- Powers through n. -/
structure Steps (x : V ⟶ₕ V) (n : ℕˢ) (p : ℕˢ → (V ⟶ₕ V)) : Prop where
  small : G.Mod n
  ok : Legal p
  zero : p 0 = Hom.id V
  step (i : ℕˢ) : i < n → p (i+1) = (p i).comp x

variable {x : V ⟶ₕ V} {n : ℕˢ} {p : ℕˢ → (V ⟶ₕ V)}

theorem Steps.grow (h : Steps x n p) (U : V.Sub) :
    ∃ W : V.Sub, W.dim ≤ U.dim + G.res n * (x.image U).leak U ∧
      ∀ i ≤ n, (p i).image U ≤ W := by
  classical
  have lp : Legal p := h.ok
  have m : G.Mod ((n+1 : ℕˢ): ℝˢ) := by
    rw [show ((n+1 : ℕˢ): ℝˢ) = n + (1 : ℝˢ) by standardize; simp]
    trop [h.small]

  have := Scale.small_hFin m
  let W (i : ℕˢ) := ⋁ₕ j : HFin (n+1), (if hval j ≤ i then (p (hval j)).image U else ⊥)
  have lw : Legal W := by unfold W; legal
  have contains (i a) (han : a ≤ n) (hai : a ≤ i) : (p a).image U ≤ W i := by
    obtain ⟨j,rfl⟩ : ∃ j : HFin (n+1), hval j = a := by
      standardize with han
      exact ⟨⟨_,Nat.lt_succ_iff.mpr han⟩,rfl⟩
    exact (ite_eq_left hai).ge.trans (Sub.le_join (fun j => if hval j ≤ i then (p (hval j)).image U else ⊥) j)
  refine ⟨W n,?_,fun i hi => contains _ i hi hi⟩
  have w0 : W 0 ≤ U := by
    refine Sub.join_le fun i => ?_
    split
    · rename_i hi
      rw [show hval i = 0 by standardize with hi; omega, h.zero,Hom.image_le]; intro; simp
    · exact bot_le
  have step (i : ℕˢ) (hi : i < n) :
      (W (i+1)).dim - (W i).dim ≤ (x.image U).leak U := by
    have le : W (i+1) ≤ (p (i+1)).image U ⊔ W i := by
      refine Sub.join_le fun j => ?_
      split
      · rename_i hj
        by_cases e : hval j = i+1
        · rw [e]; exact le_sup_left
        · exact le_sup_of_le_right (contains i _ (by standardize; omega)
            (by standardize with hj e; omega))
      · exact bot_le

    calc
      _ ≤ ((p (i+1)).image U).leak (W i) := by
            rw [Sub.leak_eq]; exact sub_le_sub_right (Sub.dim_mono le) _
      _ ≤ ((p (i+1)).image U).leak ((p i).image U) :=
            Sub.leak_anti_right _ (contains i i hi.le le_rfl)
      _ ≤ _ := by rw [h.step i hi,Hom.image_comp]; exact Hom.leak_image_le ..
  have := Scale.small_hFin h.small
  have b : (W n).dim - (W 0).dim ≤ G.res n * (x.image U).leak U := by
    rw [← Legal.sum_step (f := fun i => (W i).dim) (by unfold W; legal)]
    have eq : G.res n = G.res (hcard (HFin n)) := by simp
    rw [eq]
    refine le_trans ?_ (Scale.sum_const (I:=HFin n) _).le
    apply Scale.sum_mono
    · legal
    · legal
    intro i; exact step _ (by standardize; exact i.isLt)
  linarith [Sub.dim_mono w0]

theorem Steps.lost (h : Steps x n p) (U : V.Sub) {i} (hi : i ≤ n) :
    ((p i).image U).leak U ≤ G.res n * (x.image U).leak U := by
  obtain ⟨W,g,k⟩ := h.grow U
  refine (Sub.leak_mono_left (k i hi) U).trans ?_
  have z := k 0 (by standardize; omega)
  have l : U ≤ W := by
    rw [h.zero,Hom.image_le] at z
    exact Sub.le_iff.mpr (by simpa [Sub.le_iff,hx_mem] using z)
  rw [Sub.leak_eq,sup_eq_left.mpr l]
  linarith

variable {I : NSA.Obj.{0}} [G.Small I]


/-- Writes m as a sum of power/helper terms with nuisance budget. -/
def Words (p : ℕˢ → (V ⟶ₕ V)) (n : ℕˢ) (y : (V ⟶ₕ V)) (e : I → (V ⟶ₕ V)) (m : (V ⟶ₕ V)) : Prop :=
  ∃ w : I → (V ⟶ₕ V), Legal w ∧ (∑ₕ i, w i) = m ∧
    ∀ i, ∃ k ≤ n, w i = (p k).comp (e i) ∨ w i = (p k).comp ((e i).comp y)

variable {y m : V ⟶ₕ V} {e : I → (V ⟶ₕ V)}

theorem Words.erode (h : Words p n y e m) (U W : V.Sub)
    (grow : ∀ k ≤ n, (p k).image U ≤ W) (le : Legal e) :
    (m.image U).leak W ≤ (y.image U).leak U + Scale.sum (fun i => ((e i).image U).leak U) := by
  let E := U ⊓ y.preimage U
  refine (Sub.leak_triangle _ (m.image E) _).trans (add_le_add ?_ ?_)
  · refine (Hom.leak_image_le ..).trans ?_
    have k : U.leak E = U.leak (y.preimage U) := by simp [E,Sub.leak]
    rw [k,Hom.leak_image]
  obtain ⟨w,lw,rfl,t⟩ := h
  have l : (∑ₕ i, w i).image E ≤ ⋁ₕ i, (w i).image E := by
    rw [Hom.image_le,Sub.le_iff]
    intro x hx
    rw [Hom.mem_preimage,Hom.sum_apply]
    exact Sub.sum_mem_join (fun i => Hom.mem_image_of_mem _ hx)
  refine (Sub.leak_mono_left l W).trans ((Sub.join_leak _ W).trans ?_)
  apply Scale.sum_mono
  · legal
  · legal
  intro i
  obtain ⟨k,hk,v⟩ := t i
  have lt : (w i).image E ≤ (p k).image ((e i).image U) := by
    rcases v with v | v
    · rw [v,Hom.image_comp]
      exact Hom.image_mono _ (Hom.image_mono _ inf_le_left)
    · rw [v,Hom.image_comp,Hom.image_comp]
      exact Hom.image_mono _ (Hom.image_mono _ (Hom.image_le.mpr inf_le_right))
  exact (Sub.leak_mono_left lt W).trans
    ((Sub.leak_anti_right _ (grow k hk)).trans (Hom.leak_image_le ..))

variable {e' : I → (V ⟶ₕ V)} {f : V ⟶ₕ V}

theorem Steps.ratio_cut (h : Steps x n p) (b : m.Injective)
    (d : Words p n y e m) (t : Words p n y e' (m.comp f)) (U : V.Sub)
    (le : Legal e) (le' : Legal e') :
    (f.image U).leak U ≤ G.res n * (x.image U).leak U + 2 * (y.image U).leak U +
      Scale.sum (fun i => ((e i).image U).leak U) + Scale.sum (fun i => ((e' i).image U).leak U) := by
  obtain ⟨W,g,k⟩ := h.grow U
  rw [← b.leak_image, ← Hom.image_comp]
  have eq : W.leak (m.image U) = (m.image U).leak W + W.dim - U.dim := by
    simp [Sub.leak,b.dim_image,inf_comm]
    ring
  exact (Sub.leak_triangle _ W _).trans (by rw [eq]; linarith [d.erode U W k le,t.erode U W k le'])

theorem Steps.ratio (h : Steps x n p) (b : m.Injective)
    (d : Words p n y e m) (t : Words p n y e' (m.comp f)) (X : V.Flag)
    (le : Legal e) (le' : Legal e') :
    X.leak f X ≤ G.res n * X.leak x X + 2 * X.leak y X +
      Scale.sum (fun i => X.leak (e i) X) + Scale.sum (fun i => X.leak (e' i) X) := by
  layer v; exact h.ratio_cut b d t _ le le'
