module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quays.Fair

/-!
Factorizations on a given special curve: at classical points, choose a branch
through the main open or satellite. Verify cross-products. Conversely,
cross-products imply agreement on values in the curve.
-/

@[expose] public section
noncomputable section

open OAI.AlgebraicGeometry.Langlands

namespace OAI.NumberTheory.Langlands.LatticeModifications.Quays
open _root_.CategoryTheory AG Wall Shape _root_.OAI.NumberTheory.Langlands.Witt Gauge

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
  {Y : Wall.Deck O σ} {D : Setting R} {r : Reading D O}
  {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}
  {V E : R.Alg}

variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

variable {L : CFF.FunctionField R.k} {T U : Finset L.Places}

/-- Evaluating `Γ` lands in a given affine or local ring chart after extension.
The condition checks cross products on all fractions with compatible
scale factor (needed because `φ` is only specified on unit ball). -/
def Lands (Γ : CFF.Frame F.K U A) (φ : (F.perf A).ball →+* V)
    {Z : R.Alg} (incl : Z ⟶ L.Gen) (v : Z ⟶ V) : Prop :=
  ∀ (a b : L.Reg U) (d : Z), L.regGen U a * incl d = L.regGen U b →
  ∀ (s : (F.perf A).B) (f g : (F.perf A).ball),
    s * F.evalReg L Γ (Finset.Subset.refl U) a = f →
    s * F.evalReg L Γ (Finset.Subset.refl U) b = g → φ f * v d = φ g

lemma cross (β : CFF.Branch F.K R.k L.F) (hv : β.Valid U)
    (a b : L.Reg U) (d : L.Loc β.w)
    (e : L.regGen U a * L.locGen β.w d = L.regGen U b) :
    L.eval β a.val * L.evalLocal β d = L.eval β b.val := by
  by_cases h : β.w ∈ U
  · rw [← L.eval_of_mem β d.property, ← L.evalField_apply β (hv h),
      ← L.evalField_apply β (hv h), ← L.evalField_apply β (hv h), ← map_mul]
    exact congrArg _ e
  · rw [L.eval_of_mem β (L.mem_reg.mp a.property _ h),
      L.eval_of_mem β (L.mem_reg.mp b.property _ h),← map_mul]
    exact congrArg _ (Subtype.ext e)

variable (Γ : CFF.Frame F.K U A) (z : A →ₐ[F.K] F.K)

lemma lands_sat :
    ∃ v, Lands Γ (F.eval z).ball (L.locGen (Γ.branch z).w) v ∧
      v ≫ F.red = L.locRes (Γ.branch z).w := by
  let β := Γ.branch z
  let e := L.evalLocal β
  let v : L.Loc β.w ⟶ F.ring := CommAlgCat.ofHom {
    toFun d := ⟨e d,L.norm_evalLocal_le_one β d⟩
    map_one' := Subtype.ext (map_one e)
    map_zero' := Subtype.ext (map_zero e)
    map_add' _ _ := Subtype.ext (map_add e ..)
    map_mul' _ _ := Subtype.ext (map_mul e ..)
    commutes' _ := Subtype.ext (e.commutes _)
  }
  refine ⟨v,?_,?_⟩
  · intro a b d h s f g hf hg
    apply Subtype.ext
    change (F.eval z).app f * L.evalLocal (Γ.branch z) d = (F.eval z).app g
    rw [← hf,← hg,map_mul,map_mul,F.eval_evalReg,F.eval_evalReg,
      mul_assoc,cross (Γ.branch z) (Γ.valid _) a b d h]
  · ext d
    exact F.residue_eq.mpr (L.evalLocal_residue β d)

lemma lands_zero {w} (b : BG Y.special L T) (h : (Γ.branch z).w = w) :
    ∃ v, Lands Γ (F.eval z).ball (L.locGen w) v ∧
      (b.sat w).map (v ≫ F.red) = b.center (Γ.branch z).w := by
  subst w
  exact (lands_sat Γ z).imp fun v ⟨h,k⟩ => ⟨h,by rw [k]; rfl⟩

lemma lands_open (b : BG Y.special L T) (h : (Γ.branch z).w ∉ T) :
    ∃ v, Lands Γ (F.eval z).ball (L.regGen T) v ∧
      b.main.map (v ≫ F.red) = b.center (Γ.branch z).w := by
  obtain ⟨v,k,e⟩ := lands_sat Γ z
  exact ⟨L.regLoc h ≫ v,fun a b d p => k a b (L.regLoc h d) p,
    by rw [Category.assoc,e,RootPt.map_comp,b.off]; rfl⟩
end OAI.NumberTheory.Langlands.LatticeModifications.Quays

/-! From cross-products to factorization on evaluated curve points. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Quays
open _root_.CategoryTheory AG Wall Shape _root_.OAI.NumberTheory.Langlands.Witt Gauge

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
  {Y : Wall.Deck O σ} {D : Setting R} {r : Reading D O}
  {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}
  {V E : R.Alg}

attribute [local instance] Sea.dom

namespace Sea

lemma extend {A B K : Type} [CommRing A] [CommRing B] [Field K]
    (ι : A →+* B) (inj : Function.Injective ι)
    (frac : ∀ b : B, ∃ c a, IsUnit (ι c) ∧ ι c * b = ι a)
    (v : A →+* K) (h : ∀ c, IsUnit (ι c) → v c ≠ 0) :
    ∃ g : B →+* K, ∀ a, g (ι a) = v a := by
  let M := (IsUnit.submonoid B).comap ι
  let := ι.toAlgebra
  have : IsLocalization M B := {
    map_units y := y.property
    surj b := by
      obtain ⟨c,a,hc,e⟩ := frac b
      exact ⟨(a,⟨c,hc⟩),(mul_comm ..).trans e⟩
    exists_of_eq e := ⟨1,by rw [inj e]⟩ }
  have u (y : M) : IsUnit (v y) := (h _ y.property).isUnit
  exact ⟨IsLocalization.lift u,IsLocalization.lift_eq u⟩

lemma shrink (a b : Q.B) :
    ∃ c : Q.ball, IsUnit (c : Q.B) ∧ ‖(c : Q.B)*a‖ ≤ 1 ∧ ‖(c : Q.B)*b‖ ≤ 1 := by
  let M := max 1 (max ‖a‖ ‖b‖)
  have m1 : 1 ≤ M := le_max_left ..
  have m := one_pos.trans_le m1
  obtain ⟨x,pos,lt⟩ := NormedField.exists_norm_lt F.K (one_div_pos.mpr m)
  let s := algebraMap F.K Q.B x
  have e : ‖s‖ = ‖x‖ := norm_algebraMap' _ _
  have k {r} (hr : r ≤ M) : ‖s‖ * r ≤ 1 :=
    (mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans
      (by rw [e]; exact (le_div_iff₀ m).mp lt.le)
  exact ⟨⟨s,by simpa using k m1⟩,(norm_pos_iff.mp pos).isUnit.map _,
    (norm_mul_le ..).trans (k ((le_max_left ..).trans (le_max_right ..))),
    (norm_mul_le ..).trans (k ((le_max_right ..).trans (le_max_right ..)))⟩

lemma pour {x} (s : Sea Q x) : Nonempty s.Pour := by
  have frac (b : Q.B) :
      ∃ c a : Q.ball, IsUnit (c : Q.B) ∧ (c : Q.B) * b = a := by
    obtain ⟨c,hc,h,_⟩ := shrink b b
    exact ⟨c,⟨_,h⟩,hc,rfl⟩
  have h (c : Q.ball) (hc : IsUnit (c : Q.B)) : s.ι (s.φ c) ≠ 0 := by
    apply (map_ne_zero_iff s.ι (IsFractionRing.injective ..)).mpr
    intro e
    have a := (s.cmp 0 c).mp (by rw [e]; exact dvd_zero _)
    have nz := (hc.map x).ne_zero
    rw [show ((0 : Q.ball) : Q.B) = 0 by rfl,map_zero] at a
    exact nz (le_antisymm a (apply_nonneg ..))
  obtain ⟨g,e⟩ := extend (algebraMap Q.ball Q.B) Subtype.val_injective frac (s.ι.comp s.φ) h
  exact ⟨g,e⟩

end Sea

variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

variable {L : CFF.FunctionField R.k} {T U : Finset L.Places} {Γ : CFF.Frame F.K U A}
  {x} {s : Sea (F.perf A) x}

lemma Lands.cross {Z : R.Alg} {j : Z ⟶ L.Gen} {v}
    (h : Lands Γ s.φ j v) (e : s.Pour)
    (a b : L.Reg U) (d : Z) (r : L.regGen U a * j d = L.regGen U b) :
    e.val (F.evalReg L Γ (Finset.Subset.refl U) a) * s.ι (v d) =
      e.val (F.evalReg L Γ (Finset.Subset.refl U) b) := by
  let A' := F.evalReg L Γ (Finset.Subset.refl U)
  obtain ⟨c,hc,ha,hb⟩ := Sea.shrink (A' a) (A' b)
  apply mul_left_cancel₀ (hc.map e.val).ne_zero
  rw [← mul_assoc, ← map_mul, ← map_mul,
    e.integral ⟨_,ha⟩, e.integral ⟨_,hb⟩, ← map_mul]
  exact congrArg s.ι (h _ _ _ r c _ _ rfl rfl)

lemma Lands.mainland {v} (h : Lands Γ s.φ (L.regGen T) v)
    (tu : T ⊆ U) (e : s.Pour) : Mainland Γ e v := by
  refine ⟨tu, fun a => ?_⟩
  have k := h.cross e 1 (L.regReg tu a) a (by rw [map_one,one_mul]; rfl)
  rw [map_one,map_one,one_mul] at k
  exact (congrArg _ (F.evalReg_restrict _ _ tu _ _ (L.regReg tu a) rfl)).trans k.symm

variable {w : L.Places}

/-- Use poles to make an order at w negative. -/
lemma clear_pole (hw : w ∈ U) (a : L.Generic) (ha : a ≠ 0) :
    ∃ (c : L.Reg U) (b : L.Loc w), c.val * (a * b.val) = 1 := by
  obtain ⟨z,_,h⟩ := CFF.exists_poles U.finite_toSet
  let p : L.Reg U := L.inclReg _ z
  have ho : L.ord w p.val < 0 := by
    change L.ord w (L.incl z.val) < _
    rw [L.ord_incl]
    exact_mod_cast h w hw
  have hp : p.val ≠ 0 := by
    intro e
    simp [e] at ho
  obtain ⟨n,hn⟩ := exists_nat_gt (L.ord w a / (-L.ord w p.val))
  let c := p ^ n
  have hc : c.val ≠ 0 := pow_ne_zero _ hp
  have m : (c.val * a)⁻¹ ∈ L.localRing w := by
    rw [L.mem_localRing, L.ord_inv,L.ord_mul _ hc ha]
    change _ ≤ -(L.ord w (p.val ^ n) + _)
    rw [L.ord_pow]
    linarith [(div_lt_iff₀ (neg_pos.mpr ho)).mp hn]
  exact ⟨c, ⟨_,m⟩, (mul_assoc ..).symm.trans (mul_inv_cancel₀ (mul_ne_zero hc ha))⟩

lemma Lands.island {v} (h : Lands Γ s.φ (L.locGen w) v)
    (hw : w ∈ U) (e : s.Pour) : Island Γ e v := by
  have nz (a : L.Loc w) (ha : a.val ≠ 0) : s.ι (v a) ≠ 0 := by
    obtain ⟨c,b,k⟩ := clear_pole hw a.val ha
    have eq := h.cross e c 1 (a*b) k
    intro z
    rw [map_one,map_one,map_mul,map_mul,z,zero_mul,mul_zero] at eq
    exact zero_ne_one eq
  have tot (a : L.Generic) :
      a ∈ L.localRing w ∨ (a ≠ 0 ∧ a⁻¹ ∈ L.localRing w) := by
    refine or_iff_not_imp_left.mpr fun ha => ⟨fun h => ha (h.symm ▸ zero_mem _),?_⟩
    rw [L.mem_localRing] at ha ⊢
    rw [L.ord_inv]
    exact neg_nonneg.mpr (le_of_not_ge ha)
  have frac (a : L.Generic) :
      ∃ (c b : L.Loc w), IsUnit c.val ∧ c.val * a = b.val := by
    rcases tot a with ha|⟨a0,i⟩
    · exact ⟨1,⟨_,ha⟩,isUnit_one,one_mul _⟩
    · exact ⟨⟨_,i⟩, 1, a0.isUnit.inv, inv_mul_cancel₀ a0⟩
  obtain ⟨g,hg⟩ := Sea.extend (L.localRing w).val.toRingHom Subtype.val_injective frac
    (s.ι.comp v.hom.toRingHom) (fun a ha => nz a ha.ne_zero)
  refine ⟨g, fun a => ?_, hg⟩
  rcases tot a.val with ha|⟨a0,i⟩
  · have k := h.cross e 1 a ⟨_,ha⟩ (by rw [map_one,one_mul]; rfl)
    rw [map_one,map_one,one_mul] at k
    exact (hg ⟨_,ha⟩).trans k
  · let d : L.Loc w := ⟨_,i⟩
    apply mul_right_cancel₀ (nz d (inv_ne_zero a0))
    have k := h.cross e a 1 d (mul_inv_cancel₀ a0)
    rw [map_one,map_one] at k
    rw [k]
    change g a.val * ((s.ι.comp v.hom.toRingHom) d) = 1
    rw [← hg, ← map_mul]
    change g (a.val * a.val⁻¹) = _
    rw [mul_inv_cancel₀ a0,map_one]

end OAI.NumberTheory.Langlands.LatticeModifications.Quays
