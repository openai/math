module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.CellCorrespondence
public import OAI.NumberTheory.Transcendence.Groups.Root.Chamber

/-!
# Rationality via the big cell

In constructible-correspondence language we only need to parametrize dense subsets of
a connected algebraic group. Levi reduces this to the reductive case; here we use a
regular height and the positive and negative bands in the Lie algebra. They exponentiate,
and the resulting cell gives a dense parametrization.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Cell

attribute [local instance 100] LieRing.ofAssociativeRing

open Groups Matrix Module Set Function

abbrev RatAll (X : Type) [Preaffine X] := Rational (univ : Set X)
abbrev dimAll (X : Type) [Preaffine X] := zdim (univ : Set X)

section
variable {X Y : Type} [Preaffine X] [Preaffine Y] [Affine X] [Affine Y]
  {s : Set X}

theorem RatAll.prod (h : RatAll X) (g : RatAll Y) : RatAll (X × Y) := by
  simpa only [univ_prod_univ] using Rational.prod h g

theorem bij_corr (h : RatAll X) {f : X → Y} (hf : Regular f) (hb : Bijective f) :
    RatAll Y ∧ dimAll Y = dimAll X := by
  have hd : f '' univ = univ := by rw [image_univ, hb.2.range_eq]
  have hc := Corr.of_inj h.piece
    (show Piece (univ : Set Y) from ⟨zConstructible_univ, hd ▸ h.piece.irr.image hf⟩)
    hf (mapsTo_univ ..) (hb.1.injOn) (by rw [hd]; exact subset_zClosure)
  exact ⟨.of_corr hc h, hc.zdim_eq.symm⟩

theorem RatAll.ambient [Affine s] (h : RatAll s) : Rational s := by
  have e : Subtype.val '' (univ : Set s) = s := by rw [image_univ, Subtype.range_val]
  have hp : Piece s := by
    rw [← e]
    exact ⟨zConstructible_univ.image regular_subtype_val, h.piece.irr.image regular_subtype_val⟩
  exact h.of_le hp regular_subtype_val (fun x _ => x.prop)
    Subtype.val_injective.injOn zdim_univ_subtype.ge

end

section

variable {m n : Type} [Finite m] [Finite n]

theorem closed_module (P : Submodule ℂ (Matrix m n ℂ)) :
    ZClosed (P : Set (Matrix m n ℂ)) := regular_id.vMatrix.zClosed_mem P

theorem affine_module (P : Submodule ℂ (Matrix m n ℂ)) : Affine P :=
  (closed_module P).affine

theorem rat_module_dim (P : Submodule ℂ (Matrix m n ℂ)) :
    RatAll P ∧ dimAll P = finrank ℂ P := by
  let e := (finBasis ℂ P).equivFun.symm
  have := affine_module P
  have hr : Regular e := regular_subtype_iff.mpr (vRegular_matrix.mp
    (regular_id.vPi.map (P.subtype.comp e.toLinearMap)))
  obtain ⟨h, h'⟩ := bij_corr (.aff _) hr e.bijective
  exact ⟨h, h'.trans (zdim_Aff _)⟩

theorem rat_module (P : Submodule ℂ (Matrix m n ℂ)) : RatAll P :=
  (rat_module_dim P).1

theorem dim_module (P : Submodule ℂ (Matrix m n ℂ)) :
    dimAll P = finrank ℂ P :=
  (rat_module_dim P).2

end

variable {n : Type} [Fintype n] [DecidableEq n]
variable {G T : Subgroup (GL n ℂ)}

theorem dim_group [TangentTheory] (hG : ZClosed (G : Set (GL n ℂ))) :
    dimAll G = finrank ℂ (lieOf G) := by
  rw [hG.lieAPI.finrank_lieOf]
  exact zdim_univ_subtype

theorem rat_unipotent [LieTheory] (hG : ZClosed (G : Set (GL n ℂ))) (hu : Unipotent G) :
    RatAll G := by
  have := hG.affine_subgroup
  have : Affine (lieOf G) := affine_module (lieOf G).toSubmodule
  exact (bij_corr (X := lieOf G) (rat_module _) (hG.lieMore.regular_logEquiv_symm hu)
    (hG.lieMore.logEquiv hu).symm.bijective).1

theorem rat_torus [TorusTheory] (ht : IsTorus T) : RatAll T := by
  obtain ⟨d, e, he, -⟩ := TorusTheory.split ht
  have := ht.closed.affine_subgroup
  let f : T → Fin d → ℂ := fun t i => (e t i).val
  have hI : {z : ℂ | z ≠ 0}.Infinite := by
    exact (finite_singleton (0 : ℂ)).infinite_compl
  have hd : univ ⊆ zClosure (f '' univ) := by
    refine (zClosure_pi_grid (fun _ : Fin d => hI)).ge.trans (zClosure_mono ?_)
    intro y hy
    obtain ⟨t, h⟩ := e.surjective (fun i => Units.mk0 (y i) (hy i))
    exact ⟨t, trivial, funext fun i => congrArg Units.val (congrFun h i)⟩
  have hp : Piece (univ : Set T) := ⟨zConstructible_univ,
    zIrreducible_univ_subtype_iff.mpr ht.connected.zIrreducible_subgroup⟩
  exact .of_corr (.symm (.of_inj hp (aff_piece d)
    (regular_pi fun i => (he.apply i).units_val) (mapsTo_univ ..)
    (fun _ _ _ _ h => e.injective (funext fun i => Units.ext (congrFun h i))) hd))
    (.aff d)

/-- ad-height band: signed real part at least a. -/
def band (z : Matrix n n ℂ) (s a : ℝ) : Submodule ℂ (Matrix n n ℂ) :=
  ⨆ c : {c : ℂ // a ≤ s*c.re}, End.eigenspace (LieAlgebra.ad ℂ _ z) c.val

namespace Band

variable {z x y : Matrix n n ℂ} {s a b d : ℝ}

theorem mem {c : ℂ} (h : a ≤ s*c.re) (hx : ⁅z, x⁆ = c • x) :
    x ∈ band z s a :=
  Submodule.mem_iSup_of_mem (⟨c, h⟩ : {c : ℂ // a ≤ s*c.re})
    (End.mem_eigenspace_iff.mpr hx)

theorem of_commute (h : Commute z x) : x ∈ band z s 0 :=
  mem (c := 0) (by simp) (by simp [LieRing.of_associative_ring_bracket, h.eq])

theorem mono (h : a ≤ b) : band z s b ≤ band z s a :=
  iSup_le fun c _ hx => mem (h.trans c.prop) (End.mem_eigenspace_iff.mp hx)

theorem mul (hx : x ∈ band z s a) (hy : y ∈ band z s b) (h : d ≤ a+b) :
    x*y ∈ band z s d := by
  refine Submodule.iSup_induction (motive := fun x => x*y ∈ band z s d)
    _ hx ?_ (by simp) (fun _ _ hi hj => by rw [add_mul]; exact add_mem hi hj)
  intro c u hu
  refine Submodule.iSup_induction (motive := fun y => u*y ∈ band z s d)
    _ hy ?_ (by simp) (fun _ _ hi hj => by rw [mul_add]; exact add_mem hi hj)
  intro e v hv
  have h1 : ⁅z, u⁆ = c.val • u := End.mem_eigenspace_iff.mp hu
  have h2 : ⁅z, v⁆ = e.val • v := End.mem_eigenspace_iff.mp hv
  refine mem (c := c.val + e.val)
    (by rw [Complex.add_re, mul_add]; exact h.trans (add_le_add c.prop e.prop)) ?_
  rw [add_smul, ← smul_mul_assoc, ← mul_smul_comm e.val, ← h1, ← h2]
  simp [LieRing.of_associative_ring_bracket, mul_sub, sub_mul, mul_assoc]

theorem pow (hx : x ∈ band z s 1) (i : ℕ) : x^i ∈ band z s i := by
  induction i with
  | zero => simpa using (of_commute (s := s) (Commute.one_right z))
  | succ i ih => rw [pow_succ, Nat.cast_succ]; exact mul ih hx le_rfl

theorem nil (hx : x ∈ band z s 1) : IsNilpotent x := by
  obtain ⟨d, hd⟩ := ((LieAlgebra.ad ℂ _ z).finite_hasEigenvalue.image (fun c => s*c.re)).bddAbove
  obtain ⟨i, hi⟩ := exists_nat_gt d
  have h : band z s i ≤ ⊥ := iSup_le fun c => le_of_eq (by
    by_contra e
    exact hi.not_ge (c.prop.trans (hd ⟨_, End.hasEigenvalue_iff.mpr e, rfl⟩)))
  exact ⟨i, h (pow hx i)⟩

theorem exp (hx : x ∈ band z s 1) : (nilExp x).val - 1 ∈ band z s 1 := by
  obtain ⟨i, h⟩ := nil hx
  have h' : x^(i+1) = 0 := by rw [pow_succ, h, zero_mul]
  rw [nilExp_val (nil hx), IsNilpotent.exp_eq_sum h', Finset.sum_range_succ',
    pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_of_tower_mem _ _
    (mono (by simp) (pow hx (j+1)))

theorem prod_exp (hx : x ∈ band z s 1) (hy : y ∈ band z s 1) :
    (nilExp x * nilExp y).val - 1 ∈ band z s 1 := by
  rw [Units.val_mul]
  convert add_mem (mul (exp hx) (exp hy) (d := 1) (by norm_num))
    (add_mem (exp hx) (exp hy)) using 1
  rw [mul_sub, sub_mul, mul_one, one_mul]
  abel

private theorem disjoint_aux {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : End ℂ V) {p q : ℂ → Prop} (h : ∀ c, p c → q c → False) :
    Disjoint (⨆ c : {c // p c}, f.eigenspace c.val) (⨆ c : {c // q c}, f.eigenspace c.val) := by
  simp only [iSup_subtype]
  exact (End.eigenspaces_iSupIndep f).disjoint_biSup_biSup (s := {c | p c}) (t := {c | q c})
    (Set.disjoint_left.mpr (fun c => h c))

theorem disjoint : Disjoint (band z s 1) (band z (-s) 0) :=
  disjoint_aux (LieAlgebra.ad ℂ _ z) (p := fun c => 1 ≤ s*c.re)
    (q := fun c => 0 ≤ -s*c.re) (by intros; linarith)

variable {x' y' : Matrix n n ℂ} {t t' : GL n ℂ}
  (hx : x ∈ band z s 1) (hx' : x' ∈ band z s 1)
  (hy : y ∈ band z (-s) 1) (hy' : y' ∈ band z (-s) 1)
  (ht : Commute z t.val) (ht' : Commute z t'.val)
  (he : nilExp x * t * nilExp y = nilExp x' * t' * nilExp y')
include hx hx' hy hy' ht ht' he

theorem unique_left : x = x' := by
  have hm : nilExp (-x) * nilExp x' =
      t * (nilExp y * nilExp (-y')) * t'⁻¹ := by
    rw [nilExp_neg, nilExp_neg, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, he]
    simp [mul_assoc]
  have hyy : (nilExp y * nilExp (-y')).val ∈ band z (-s) 0 :=
    sub_add_cancel (nilExp y * nilExp (-y')).val 1 ▸ add_mem
      (mono zero_le_one (prod_exp hy (neg_mem hy'))) (of_commute (Commute.one_right z))
  have h1 : nilExp (-x) * nilExp x' = 1 := by
    refine Units.ext (sub_eq_zero.mp
      (Submodule.disjoint_def.mp disjoint _ (prod_exp (neg_mem hx) hx') ?_))
    rw [hm]
    exact sub_mem (mul (mul (of_commute ht) hyy (d := 0) (by simp))
      (of_commute ht'.units_inv_right) (by simp)) (of_commute (Commute.one_right z))
  rw [nilExp_neg, inv_mul_eq_one] at h1
  rw [← nilLog_nilExp (nil hx), ← nilLog_nilExp (nil hx'), h1]

theorem unique : x = x' ∧ t = t' ∧ y = y' := by
  obtain rfl := unique_left hx hx' hy hy' ht ht' he
  have hxx : -x ∈ band z (- -s) 1 := by rw [neg_neg]; exact neg_mem hx
  obtain rfl := neg_injective (unique_left (neg_mem hy) (neg_mem hy') hxx hxx
    ht.units_inv_right ht'.units_inv_right (by
      simpa only [nilExp_neg, _root_.mul_inv_rev, mul_assoc] using congrArg Inv.inv he))
  exact ⟨rfl, mul_left_cancel (mul_right_cancel he), rfl⟩

end Band

namespace Big

open Root

variable [TorusTheory] (C : Chamber G T)

def P (C : Chamber G T) (s : ℝ) : Submodule ℂ (Matrix n n ℂ) :=
  band C.z.val s 1 ⊓ (lieOf G).toSubmodule

theorem span :
    (lieOf G).toSubmodule ≤ P C 1 ⊔ ((lieOf T).toSubmodule ⊔ P C (-1)) := by
  let D := P C 1 ⊔ ((lieOf T).toSubmodule ⊔ P C (-1))
  suffices ⊤ ≤ D.comap (lieOf G).toSubmodule.subtype from fun x hx => @this ⟨x, hx⟩ trivial
  rw [← iSup_adjWeight C.torus.toIsTorus C.torus.le]
  refine iSup_le fun χ x hx => ?_
  rw [mem_adjWeight] at hx
  change x.val ∈ D
  by_cases he : χ = 1
  · subst χ
    exact (show (lieOf T).toSubmodule ≤ D from le_sup_of_le_right le_sup_left)
      (C.weight_one.mp hx)
  by_cases hz : x.val = 0
  · rw [hz]
    exact D.zero_mem
  have hr := hx.regular C.torus.le hz
  have hn := C.reg ⟨he, hr, _, hz, hx⟩
  obtain ⟨i, hi⟩ := diff_int C.torus.toIsTorus hr C.z
  have ha := hx.act C.torus.le (incl C.z)
  rw [hi] at ha hn
  rcases lt_or_gt_of_ne (by exact_mod_cast hn : i ≠ 0) with h|h
  · refine (show P C (-1) ≤ D from le_sup_of_le_right le_sup_right)
      ⟨Band.mem ?_ ha, x.prop⟩
    rw [Complex.intCast_re, neg_one_mul]
    exact_mod_cast (by omega : 1 ≤ -i)
  · refine (show P C 1 ≤ D from le_sup_left) ⟨Band.mem ?_ ha, x.prop⟩
    rw [Complex.intCast_re, one_mul]
    exact_mod_cast (by omega : 1 ≤ i)

theorem dim :
    finrank ℂ (lieOf G) ≤
      finrank ℂ (P C 1) + (finrank ℂ (lieOf T) + finrank ℂ (P C (-1))) := by
  refine (Submodule.finrank_mono (span C)).trans ?_
  change _ ≤ finrank ℂ (P C 1) +
    (finrank ℂ (lieOf T).toSubmodule + finrank ℂ (P C (-1)))
  have h (A B : Submodule ℂ (Matrix n n ℂ)) :
      finrank ℂ ↥(A ⊔ B) ≤ finrank ℂ A + finrank ℂ B := by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq]
    exact Nat.le_add_right _ _
  exact (h _ _).trans (Nat.add_le_add_left (h _ _) _)

theorem commute (t : T) : Commute C.z.val t.val.val := by
  have e := (C.weight_one.mpr (incl C.z).prop).conj t
  rw [MonoidHom.one_apply, Units.val_one, one_smul] at e
  refine (show t.val.val * (incl C.z).val = (incl C.z).val * t.val.val from ?_).symm
  simpa using congrArg (· * t.val.val) e

include C in
theorem rat : RatAll G := by
  have := C.closed.affine_subgroup
  have := C.torus.closed.affine_subgroup
  have := affine_module (P C 1)
  have := affine_module (P C (-1))
  let X := P C 1 × T × P C (-1)
  have hX : RatAll X := (rat_module _).prod ((rat_torus C.torus.toIsTorus).prod (rat_module _))
  have he (s) (x : P C s) := C.closed.lieAPI.nilExp_mem (Band.nil x.prop.1) x.prop.2
  let f : X → G := fun p =>
    ⟨_, G.mul_mem (G.mul_mem (he _ p.1) (C.torus.le p.2.1.prop)) (he _ p.2.2)⟩
  have hf : Regular f :=
    (((regular_fst.subtype_val.toNilExp (fun p => Band.nil p.1.prop.1)).mul
      regular_snd.fst.subtype_val).mul
        (regular_snd.snd.subtype_val.toNilExp (fun p => Band.nil p.2.2.prop.1))).subtype_mk _
  refine hX.of_le ⟨zConstructible_univ,
    zIrreducible_univ_subtype_iff.mpr C.connected.zIrreducible_subgroup⟩ hf (mapsTo_univ ..) ?_ ?_
  · rintro p _ q _ e
    obtain ⟨h₁, h₂, h₃⟩ := Band.unique p.1.prop.1 q.1.prop.1 p.2.2.prop.1 q.2.2.prop.1
      (commute C p.2.1) (commute C q.2.1) (congrArg Subtype.val e)
    exact Prod.ext (Subtype.ext h₁) (Prod.ext (Subtype.ext h₂) (Subtype.ext h₃))
  · unfold X
    rw [zdim_univ_prod, zdim_univ_prod]
    change dimAll G ≤ dimAll (P C 1) + (dimAll T + dimAll (P C (-1)))
    rw [dim_group C.closed, dim_group C.torus.closed,
      dim_module, dim_module]
    exact dim C

end Big

variable [TorusTheory]

theorem rat_reductive (hG : ZClosed (G : Set (GL n ℂ)))
    (hc : ZConnected (G : Set (GL n ℂ))) (hr : Reductive G) : RatAll G := by
  obtain ⟨T, ht⟩ := exists_isMaxTorus G
  have b : Root.Base G T := ⟨hG, hc, hr, ht⟩
  obtain ⟨C⟩ := b.exists_chamber
  exact Big.rat C

theorem rat_group (hG : ZClosed (G : Set (GL n ℂ)))
    (hc : ZConnected (G : Set (GL n ℂ))) : RatAll G := by
  obtain ⟨L, hL, -⟩ := hG.theory.exists_levi (definedOver_complex _)
  have := hG.affine_subgroup
  have := hL.closed.affine_subgroup
  have := hG.theory.radical_closed.affine_subgroup
  have hcL : ZConnected (L : Set (GL n ℂ)) := by
    have e : (fun g => (hL.proj hG g).val) '' univ = L := by
      refine Subset.antisymm (image_subset_iff.mpr fun _ _ => (hL.proj hG _).prop) ?_
      exact fun l hl => ⟨_, trivial, congrArg Subtype.val (hL.proj_inclusion hG ⟨l, hl⟩)⟩
    exact e ▸ hc.univ_subgroup.image (hL.regular_proj hG).subtype_val
  exact (bij_corr ((rat_reductive hL.closed hcL hL.reductive).prod
    (rat_unipotent hG.theory.radical_closed hG.theory.radical_unipotent))
    (hL.regular_decomp_symm hG) (hL.decomp hG).symm.bijective).1

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Cell
