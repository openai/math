module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleOrientation
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness
import OAI.NumberTheory.Transcendence.PeriodRelations.EtaleTrace
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Formula
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Smooth
import OAI.NumberTheory.Transcendence.Deep.PBC.SpecialVanishing
import OAI.NumberTheory.Transcendence.Geo.Proj.Normalization
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Support purity and ample class on ℓ-adic cohomology

Étale contributions to the oriented theory:

* weak purity for primes; also with the specified class;
* support annihilation;
* degree zero;
* nonvanishing of top ample power.

Also concludes the oriented theory node using Künneth.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.etaleQ

open Deep

variable {k : Type} [Field k] {ℓ : ℕ} [Fact ℓ.Prime]
  {X Y Z : SchFT k} {r : ℕ} {i : ℤ}

local notation "Q" => ℚ_[ℓ]

open Function
open scoped nonZeroDivisors

/-- Lifting from the kernel over ℚ to the kernel over ℤ in an adic tower. -/
lemma lift_kernel {A B : ATower ℓ} (f : A.Hom B) (x : A.Rat) (h : f.rat x = 0) :
    ∃ (a : Q) (y : A.Lim), x = a • A.toRat y ∧ f.lim y = 0 := by
  obtain ⟨a,y,rfl⟩ := A.exists_smul_toRat x
  by_cases ha : a = 0
  · exact ⟨a,0,by simp [ha],map_zero _⟩
  rw [map_smul, smul_eq_zero_iff_right ha, ATower.Hom.rat_toRat,
    ← map_zero B.toRat] at h
  obtain ⟨s,hs⟩ := IsLocalizedModule.exists_of_eq (S := ℤ_[ℓ]⁰) h
  let b := algebraMap ℤ_[ℓ] Q s.val
  have hb : b ≠ 0 := (IsLocalization.map_units Q s).ne_zero
  refine ⟨a*b⁻¹, s.val • y, ?_, ?_⟩
  · rw [map_smul, ← IsScalarTower.algebraMap_smul Q s.val, smul_smul,
      show a*b⁻¹*b = a from inv_mul_cancel_right₀ hb a]
  · rw [map_smul]
    simpa only [Submonoid.smul_def, smul_zero] using hs

variable (ℓ)

lemma rat_base :
    Bijective (fun a : Q => a • (ATower.base ℓ).toRat (ATower.baseLift ℓ 1)) := by
  simp only [ATower.smul_toRat]
  let e := LinearEquiv.ofBijective _ (ATower.baseLift_bijective ℓ)
  have h := ((TensorProduct.rid ℤ_[ℓ] Q).symm.trans
    (TensorProduct.congr (LinearEquiv.refl _ Q) e)).bijective
  convert h using 1
  funext x
  simp [e]

public lemma h0 (X : SchFT k) [ConnectedSpace X.X] :
    Bijective (fun a : Q => a • (etaleQ k ℓ).one X) := by
  have h := ((Et.constTower X.X ℓ).rat_bijective
    (fun _ => Et.bijective_constClass _ _)).comp (rat_base ℓ)
  simp only [Function.comp_def, map_smul, ATower.Hom.rat_toRat] at h
  exact h

public lemma pull_finite [EtIntegralBC.{0}] [Smooth X.π] [ConnectedSpace X.X]
    (f : Y ⟶ X) [IsFinite f.hom] [AlgebraicGeometry.Surjective f.hom] (i : ℤ) :
    Injective ((etaleQ k ℓ).pull f i) := by
  obtain ⟨N,hN,h⟩ := EtaleTrace.finite_cover f.hom X.π
  change Injective (Et.pullTower ℓ i f.hom).rat
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a,y,rfl,hy⟩ := lift_kernel (Et.pullTower ℓ i f.hom) x hx
  have h0 : N • y = 0 := by
    apply ATower.Lim.ext
    intro n
    exact h _ i (y n) (congrArg (fun (z : Et.cohomZ Y.X ℓ i) => z n) hy)
  rw [← smul_eq_zero_iff_right (show (N : Q) ≠ 0 by exact_mod_cast hN.ne'),
    smul_comm, Nat.cast_smul_eq_nsmul, ← map_nsmul, h0, map_zero, smul_zero]

public lemma annihilate [EtIntegralBC.{1}]
    (d : Y ⟶ X) (j : Z ⟶ X) [IsClosedImmersion d.hom] [IsOpenImmersion j.hom]
    (h : Set.range j.hom = (Set.range d.hom)ᶜ)
    {r s : ℤ} {x : (etaleQ k ℓ).g X r} {y : (etaleQ k ℓ).g X s}
    (hx : (etaleQ k ℓ).pull d r x = 0) (hy : (etaleQ k ℓ).pull j s y = 0) :
    (etaleQ k ℓ).cup X rfl x y = 0 := by
  obtain ⟨a,u,rfl,hu⟩ := lift_kernel (Et.pullTower ℓ r d.hom) x hx
  obtain ⟨b,v,rfl,hv⟩ := lift_kernel (Et.pullTower ℓ s j.hom) y hy
  have e : (Et.cupTower ℓ rfl).lim u v = 0 := by
    apply ATower.Lim.ext
    intro n
    have sup : Et.SupportedClass (Set.range d.hom) (v n) :=
      CxSh.exists_supported_cycle _ j.hom h.ge _ rfl (CxSh.Arrow.isPull_const_id _ _)
        _ (congrArg (fun (z : Et.cohomZ Z.X ℓ s) => z n) hv)
    change Et.cupH rfl (u n) (v n) = 0
    rw [Et.cupH_comm, Et.cup_vanish (y := u n) d.hom _ sup
      (congrArg (fun (z : Et.cohomZ Y.X ℓ r) => z n) hu), smul_zero]
  change (Et.cupTower ℓ rfl).rat _ _ = 0
  rw [map_smul, map_smul, LinearMap.smul_apply, ATower.BiHom.rat_toRat, e, map_zero,
    smul_zero, smul_zero]

variable {ℓ}

section

variable [IsAlgClosed k] [LocalEtaleClass] [Smooth X.π]
  (z : EtBasis ℓ k) (x : X.X) (hx : Order.coheight x = r)
  (j : Y ⟶ X) [IsOpenImmersion j.hom]
  (hj : Set.range j.hom = (closure {x})ᶜ)

include z hx hj

public lemma purity_low (hi : i < 2*r) : Injective ((etaleQ k ℓ).pull j i) := by
  apply (Et.pullTower ℓ i j.hom).rat_injective
  intro n
  change Injective (Et.pullH (ZMod (ℓ^n)) j.hom i)
  rw [injective_iff_map_eq_zero]
  intro v h
  obtain ⟨w,rfl⟩ := (EtaleSupport.exact_mid j.hom hj i v).mp h
  have := (LocalEtaleClass.existence (z.atLevel n) X r x hx).2.2 i hi
  rw [this.elim w 0, map_zero]

public lemma kernel (v : (etaleQ k ℓ).g X (2*r)) :
    (etaleQ k ℓ).pull j (2*r) v = 0 ↔
      ∃ a : Q, a • etaleZ.toQ ℓ X (2*r) (etaleZ.cl z X r (.prime x hx)) = v := by
  let u : (Et.tower X.X ℓ (2*r)).Lim := etaleZ.cl z X r (.prime x hx)
  let map := ((Et.cupTower ℓ (add_zero (2*r : ℤ))).applyHom u).comp (Et.constTower X.X ℓ)
  have eq (n) (b : ZMod (ℓ^n)) : map.f n b = b • u n :=
    Et.cupH_constClass (u n) b
  have exactrat : Exact map.rat (Et.pullTower ℓ (2*r) j.hom).rat := by
    apply ATower.Hom.rat_exact
    intro n w
    let c := etale.supported (z.atLevel n) X r x
    have un : u n = EtaleSupport.forget c :=
      (etaleZ.level_cl z X r n (.prime x hx)).trans (etale.cl_prime _ _ _ _ hx)
    refine (EtaleSupport.exact_mid j.hom hj _ w).trans ⟨?_,?_⟩
    · rintro ⟨g,rfl⟩
      obtain ⟨b,hb⟩ := (LocalEtaleClass.existence (z.atLevel n) X r x hx).2.1.2 g
      exact ⟨b, by rw [eq, un, ← map_smul, show b • c = g from hb]⟩
    · rintro ⟨b,rfl⟩
      exact ⟨b • c, by rw [eq, un, map_smul]⟩
  have em : map.lim (ATower.baseLift ℓ 1) = u := by
    apply ATower.Lim.ext
    intro n
    rw [ATower.Hom.lim_apply, eq, ATower.baseLift_apply, map_one, one_smul]
  refine (exactrat v).trans ?_
  rw [Set.mem_range, (rat_base ℓ).2.exists]
  simp only [map_smul, ATower.Hom.rat_toRat, em]
  rfl

public lemma purity_rank :
    Module.rank Q (LinearMap.ker ((etaleQ k ℓ).pull j (2*r))) ≤ 1 := by
  rw [rank_le_one_iff]
  refine ⟨⟨_, (kernel z x hx j hj _).mpr ⟨1, one_smul _ _⟩⟩, fun v => ?_⟩
  obtain ⟨a,h⟩ := (kernel z x hx j hj v.1).mp v.2
  exact ⟨a,Subtype.ext h⟩

end

section

open Limits
local notation "H" => etaleQ k ℓ
variable (z : EtBasis ℓ k) [EtaleBundleFormula]

lemma power [ConnectedSpace Y.X] (d : ℕ) (π : X ⟶ Y) (L : X.X.Line)
    (h : FamilySpace π.hom (d+1) L) :
    (H).pow X (c1 z X L) d (mul_comm _ _) ≠ 0 := by
  let j := Fin.last d
  let i : ℤ := 2*d
  intro e
  have sub : Subsingleton ((H).g Y (i - 2*j.val)) := by
    suffices ∀ x : (H).g Y (i - 2*j.val), x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
    intro x
    let a : ∀ b : Fin (d+1), (H).g Y (i - 2*b.val) := Pi.single j x
    have : a = 0 := ((EtaleBundleFormula.rational z (fun _ => True)).pbf trivial trivial π h i).1 (by
      rw [map_zero, Coh.pbfMap_apply]
      apply Finset.sum_eq_zero
      intro b _
      by_cases hb : b = j
      · subst b
        have e' : (H).pow X (c1 z X L) j.val (mul_comm _ _) = 0 := e
        rw [e', map_zero, LinearMap.zero_apply]
      · simp [a,hb])
    simpa only [a, Pi.single_eq_same, Pi.zero_apply] using congrFun this j
  rw [show i - 2*(j.val : ℤ) = 0 from sub_self _] at sub
  exact zero_ne_one ((h0 ℓ Y).1 (sub.elim ..))

public lemma ample [EtIntegralBC.{0}] [IsAlgClosed k] (hx : SP X)
    (conn : ConnectedSpace X.X) {d : ℕ} (hd : SmoothOfRelativeDimension d X.π) :
    ∃ L : X.X.Line, L.IsVeryAmple X.π ∧ (H).cTotal (c1 z) X L ^ d ≠ 0 := by
  obtain ⟨_,_⟩ := hx
  have := X.π.isIntegral_of_smooth
  have := IsProjective.isProper X.π
  let x : X.X := Classical.ofNonempty
  obtain ⟨L,hL⟩ := IsProjective.exists_isVeryAmple X.π
  refine ⟨L,hL,?_⟩
  have dim := (X.π.rdim_eq_dim x).symm
  rw [(Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp hd).2] at dim
  obtain ⟨s,hs,hsx⟩ := hL.globallyGenerated x
  obtain ⟨t,ht,-,fin,sur⟩ := hL.noether_normalization X.π dim hs
    ((X.X.unitOpen s).isOpen.dense ⟨x,hs.mem_unitOpen.mpr hsx⟩)
  let T := Sp k ⨯ PSpace (Fin (d+1))
  have : IsSFT (prod.fst : T ⟶ _) := ⟨⟩
  let P : SchFT k := ⟨T,prod.fst⟩
  let f : X ⟶ P := ⟨prod.lift X.π ht.hom, prod.lift_fst ..⟩
  have : IsFinite f.hom := fin
  have : AlgebraicGeometry.Surjective f.hom := sur
  have : ConnectedSpace P.X := f.hom.surjective.connectedSpace f.hom.continuous
  have : Smooth P.π := inferInstanceAs (Smooth (prod.fst : T ⟶ _))
  have : ConnectedSpace (SFT.base (Sp k)).X := inferInstanceAs (ConnectedSpace (Sp k))
  let M : P.X.Line := Scheme.Hom.lineMap prod.snd (PSpace.O1 (Fin (d+1)))
  have e : (f.hom.lineMap M).Isomorphic L := by
    change ((prod.lift X.π ht.hom).lineMap
      (Scheme.Hom.lineMap prod.snd (PSpace.O1 (Fin (d+1))))).Isomorphic _
    rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, prod.lift_snd]
    exact ht.hom_lineMap
  rw [Coh.cTotal, ← Coh.incl_pow _ _ _ _ (mul_comm _ _), Ne, map_eq_zero_iff _ ((H).incl_injective ..),
    ← c1_iso z e, ← pull_c1 z f M,
    ← (law ℓ (fun _ => True)).pull_pow trivial trivial]
  exact (map_eq_zero_iff _ (pull_finite ℓ f _)).not.mpr
    (power z d P.toBase M (FamilySpace.fst _ _))

end

section Kunneth

open FinitePlaces.EtaleRealization
open scoped TensorProduct

local notation "H" => etaleQ k ℓ

def swap (X Y : SchFT k) (n : ℤ) :
    KSum ℓ Y.X X.X n →ₗ[Q] (H).Total X ⊗[Q] (H).Total Y :=
  DirectSum.toModule _ _ _ (fun i => Cx.sign (i*(n-i)) •
    ((TensorProduct.map ((H).incl X (n-i)) ((H).incl Y i)).comp
      (TensorProduct.comm _ _ _).toLinearMap))

lemma swap_inc (n i : ℤ) (x : (H).g X (n-i)) (y : (H).g Y i) :
    swap X Y n (kInc ℓ Y.X X.X n i y x) =
      Cx.sign (i*(n-i)) • ((H).incl X _ x ⊗ₜ[Q] (H).incl Y _ y) := by
  rw [kInc, LinearMap.compr₂_apply, swap, DirectSum.toModule_lof]
  rfl

variable (f : Z ⟶ X) (g : Z ⟶ Y) (h : IsProduct ℓ g.hom f.hom)

def split : (H).Total Z →ₗ[Q] (H).Total X ⊗[Q] (H).Total Y :=
  (H).totalLift Z fun n =>
    (swap X Y n).comp (LinearEquiv.ofBijective _ (h n)).symm.toLinearMap

lemma split_incl (n : ℤ) (u : KSum ℓ Y.X X.X n) :
    split f g h ((H).incl Z n (kMap ℓ g.hom f.hom n u)) = swap X Y n u := by
  rw [split, Coh.totalLift_incl, LinearMap.comp_apply]
  exact congrArg _ ((LinearEquiv.ofBijective _ (h n)).symm_apply_apply u)

lemma cross_split (u : (H).Total Z) :
    (H).cross f g (split f g h u) = u := by
  induction u using Coh.Total.induction with
  | zero => rw [map_zero,map_zero]
  | add _ _ x y => rw [map_add,map_add,x,y]
  | incl n z =>
    obtain ⟨u,rfl⟩ := (h n).2 z
    rw [split_incl]
    induction u using kSum_induction with
    | zero => simp only [map_zero]
    | add _ _ x y => simp only [map_add, x, y]
    | inc i y x =>
      rw [swap_inc,kMap_inc,map_zsmul,Coh.cross_tmul,Coh.pullTotal_incl,Coh.pullTotal_incl]
      let xu := (H).pull f _ x
      let yu := (H).pull g _ y
      change _ = (H).incl Z n ((H).cup Z (by omega) yu xu)
      rw [Coh.comm,map_zsmul,Coh.incl_cup]
      rfl

include h in
lemma bijective_cross : Bijective ((H).cross f g) := by
  suffices hs : Function.Surjective (split f g h) from
    ⟨by
      rintro a b e
      obtain ⟨_,rfl⟩ := hs a
      obtain ⟨_,rfl⟩ := hs b
      rw [cross_split,cross_split] at e
      rw [e], fun z => ⟨_,cross_split f g h z⟩⟩
  intro t
  let S := LinearMap.range (split f g h)
  change t ∈ S
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => exact S.add_mem ha hb
  | tmul x y =>
    induction x using Coh.Total.induction with
    | zero => rw [TensorProduct.zero_tmul]; exact S.zero_mem
    | add _ _ ha hb => rw [TensorProduct.add_tmul]; exact S.add_mem ha hb
    | incl j x =>
      induction y using Coh.Total.induction with
      | zero => rw [TensorProduct.tmul_zero]; exact S.zero_mem
      | add _ _ ha hb => rw [TensorProduct.tmul_add]; exact S.add_mem ha hb
      | incl i y =>
        obtain ⟨n,rfl⟩ : ∃ n, j = n-i := ⟨i+j, by omega⟩
        refine ⟨Cx.sign (i*(n-i)) • (H).incl Z n
          (kMap ℓ g.hom f.hom n (kInc ℓ Y.X X.X n i y x)), ?_⟩
        rw [map_zsmul, split_incl, swap_inc, smul_smul, Cx.sign_mul_self, one_smul]

end Kunneth

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.etaleQ

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

open FinitePlaces.EtaleRealization

public theorem EtaleOrientation.assemblyStep [EtaleBundleFormula] [LocalEtaleClass]
    [Finiteness] [Kunneth] [EtIntegralBC.{0}] [EtIntegralBC.{1}] :
    EtaleOrientation where
  oriented {_} _ _ {ℓ} _ z := {
    toBundleFormula := EtaleBundleFormula.rational z SQP
    h0 {X} _ _ := etaleQ.h0 ℓ X
    kunneth {X Y _} hx hy f g sq := by
      have := hx.2
      have := IsProjective.isProper X.π
      have := hy.1
      exact etaleQ.bijective_cross f g (Kunneth.proper sq.flip z.ne_zero
        (Finiteness.smooth Y.π z.ne_zero))
    ample := etaleQ.ample z
    purity {X _} hx x j _ hr := by
      have := hx.1
      exact ⟨fun _ => etaleQ.purity_low z x (coheight_eq X x) j hr,
        etaleQ.purity_rank z x (coheight_eq X x) j hr⟩
    annihilate {_ _ _} _ _ d j _ _ hr {_ _} _ _ := fun hx hy => etaleQ.annihilate ℓ d j hr hx hy
  }

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
