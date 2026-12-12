module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NFixedTop
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NReversal
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NAlgebraic
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NIdentification

/-! # Motivated classes are fixed -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back

open Betti Function

variable {X Y : SP} {i j k : ℤ}

def Fix (X : SP) (i : ℤ) : Submodule ℚ (X.H ℚ i) where
  carrier := {x | ∀ g : Op, g.chi = 1 → g.act X i (cx x) = cx x}
  zero_mem' _ _ := by simp
  add_mem' a b g hg := by rw [map_add, map_add, a g hg, b g hg]
  smul_mem' r _ a g hg := by rw [map_smul, map_rat_smul, a g hg]

lemma fix_unit (X : SP) : one X ∈ Fix X 0 := fun g _ => by rw [cx_one]; exact g.unit X

lemma op_pb (g : Op) (f : X.alg ⟶ Y.alg) (x : Y.H ℂ i) :
    g.act X i (pb f x) = pb f (g.act Y i x) := g.pull ..

lemma fix_pb (f : X.alg ⟶ Y.alg) {x} (hx : x ∈ Fix Y i) : pb f x ∈ Fix X i :=
  fun g hg => by rw [cx_pb, op_pb, hx g hg]

lemma fix_cup (a : i+j=k) {x y} (hx : x ∈ Fix X i) (hy : y ∈ Fix X j) :
    cupH a x y ∈ Fix X k :=
  fun g hg => by rw [cx_cup, g.cup, hx g hg, hy g hg]

variable [Kit]

lemma fix_pf (f : X.alg ⟶ Y.alg) (e) {x} (hx : x ∈ Fix X i) :
    pf f e x ∈ Fix Y j := by
  let k := 2 * (Y.dim : ℤ) - j
  have a : j+k = 2 * Y.dim := by dsimp [k]; omega
  have b : i+k = 2 * X.dim := by omega
  let F : X.H ℂ (2 * X.dim) →ₗ[ℂ] Y.H ℂ (2 * Y.dim) :=
    (bc _ _).lift (cx ∘ₗ pf f (by omega))
  have top (y : Y.H ℂ k) : cupH a (cx (pf f e x)) y = F (cupH b (cx x) (pb f y)) := by
    induction y using (bc Y k).inductionOn with
    | add _ _ h h' => simp only [map_add,h,h']
    | smul _ _ h => simp only [map_smul,h]
    | tmul y =>
      unfold F
      rw [← cx_cup, ← cx_pb, ← cx_cup, projection _ _ _ b, IsBaseChange.lift_eq]
      rfl
  intro g hg
  refine sub_eq_zero.mp (pdC a (fun y => ?_))
  obtain ⟨y,rfl⟩ := (g.act Y k).surjective y
  have s : cupH b (cx x) (pb f (g.act Y _ y)) = cupH b (cx x) (pb f y) := by
    simpa only [g.top_fixed_of_chi_one hg, hx g hg, op_pb] using (g.cup X b (cx x) (pb f y)).symm
  rw [map_sub, LinearMap.sub_apply, ← g.cup, g.top_fixed_of_chi_one hg,
    top, top, s, sub_self]

lemma fix_rev (c : Rule ℚ) {L : X.H ℚ 2} {e : X.Emb} (p : e.Polarity L)
    (d : i+j = 2 * X.dim) {x} (hx : x ∈ Fix X i) :
    rev c L d x ∈ Fix X j := by
  intro g hg
  let C : Rule ℂ := fun n r => c n r
  have hl := pol_hl p
  have aux (f : ∀ k, X.H ℚ k →ₗ[ℚ] X.H ℂ k)
      (h : ∀ (a b r d) (x : X.H ℚ a), f b (pw L r d x) = pw (cx L) r d (f a x))
      (y : X.H ℚ i) :
      f j (rev c L d y) = rev C (cx L) d (f i y) := by
    induction y using hl.ind with
    | zero => simp
    | add _ _ a b => simp only [map_add,a,b]
    | str n r hr a u hu =>
      have hu' : Prim (cx L) n (f _ u) := by
        change pw _ _ _ _ = 0
        rw [← h, pw_vanish hu _ (by omega), map_zero]
      rw [rev_str hl c d n r hr a u hu, map_smul, h, h,
        rev_str hl.cx' C d n r hr a _ hu']
      dsimp [C]
      rw [Rat.cast_smul_eq_qsmul]
  have lhs : g.act X j (cx (rev c L d x)) = rev C (cx L) d (g.act X i (cx x)) := by
    refine aux (fun k => ((g.act X k).toLinearMap.restrictScalars ℚ) ∘ₗ cx) ?_ x
    intro a b r d u
    change g.act X b (cx (pw L r d u)) = pw (cx L) r d (g.act X a (cx u))
    rw [cx_pw, g.on_power, g.fixed_pol hg p]
  rw [lhs, hx g hg, aux (fun _ => cx) (fun _ _ => cx_pw L)]

variable [AlgKit]

lemma alg_fix (X : SP) (i : ℤ) : X.algebraic i ≤ Fix X i :=
  alg_le (fun _ f e => fix_pf f e (fix_unit _))

lemma motivated_fix (c : Rule ℚ) {allowed} (h : X.Enough allowed) :
    X.motivatedSpan c allowed i ≤ Fix X i := by
  rw [motivatedSpan, Submodule.span_le]
  rintro x ⟨Y,a,b,u,hu,v,hv,L,hL,s,hs,hx⟩
  obtain ⟨e,p⟩ := h.valid Y L hL
  obtain ⟨d,r,rfl⟩ := exists_of_push hx
  have hl := pol_hl p
  have he : s = rev c L (by omega) :=
    (rev_uniq hl c _).unique hs (rev_str hl c _)
  subst s
  exact (Fix X i).smul_mem _ (fix_pf _ _ (fix_cup _ (alg_fix _ _ hu)
    (fix_rev c p _ (alg_fix _ _ hv))))

end OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back
