module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor
public import OAI.NumberTheory.Langlands.LatticeModifications.RadialAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Afterimage
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Normal
import OAI.NumberTheory.Langlands.Witt.Adic

/-!
# Finite library at the first residual depth
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Sight

open Matrix Coil Digit

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {a : S.QuakeShape} {s : Bool} {p : Nat.Primes}
  (m : Mosaic (a.arr s).word) (l : m.Levels)
  (L : S.Scope p)

private abbrev ball (p : Nat.Primes) : Type := unitBall (Tilt p (Cp p))
private abbrev coeff (p : Nat.Primes) : AinfC p →+* ball p := WittVector.constantCoeff

set_option backward.isDefEq.respectTransparency.types false in
private lemma short_pose {x y : m.Bases (AinfC p)}
    (h : m.sendBases (coeff p) x = m.sendBases (coeff p) y) :
    Tags.String.Box (Tags.depth p (Tilt p (Cp p))) (fun _ => Digit.logP p)
      (a.mint s L m l x) (a.mint s L m l y) := by
  constructor
  · intro v
    rw [QuakeShape.mint,Mosaic.strike_lat,QuakeShape.mint,Mosaic.strike_lat]
    have hz : (beta p).z.val - (pTag p).z.val ∈ Fr.ideal p (logP p) := by
      rw [pTag_val]; exact mist_beta
    have he := m.mk_face_congr l Witt.Frame.algebraMap_injective
      (coeff p) p.val (fun b => (Witt.p_dvd b).mpr)
      (pTag p).z (by rw [pTag_val,map_natCast]) h v
    refine (m.close_face_z l _ x hz v).trans (Eq.trans (congrArg (Coset.reduce _) he)
      (m.close_face_z l _ y hz v).symm)
  · intro i
    simp only [QuakeShape.mint,Tags.Framed.string_aux,Tags.Framed.auxFrame_eq,
      Mosaic.strike_data]
    exact Coset.Close.refl ..

private def roots : Set (ball p) := {x | x ^ p.val ^ orderOf L.perm = x}

open Polynomial in
private lemma roots_finite : (roots L).Finite := by
  let n := p.val ^ orderOf L.perm
  have hn : 1 < n := one_lt_pow₀ p.prop.one_lt (orderOf_pos L.perm).ne'
  apply (finite_setOfPred_isRoot (p := (X ^ n - X : Polynomial (ball p))) ?_).subset
  · intro x h
    rw [Set.mem_ofPred,IsRoot.def,eval_sub,eval_pow,eval_X,sub_eq_zero]
    exact h
  · rw [sub_ne_zero]
    intro h
    exact hn.ne' (by simpa using congrArg natDegree h)

private lemma shade_roots (A : Anchor L) (e i j) :
    coeff p ((A.shade e).val i j) ∈ roots L := by
  have h : Gauge.shiftMap L.perm Witt.Frame.frob.toRingHom
        (Gauge.map (algebraMap (AinfC p) (FrameC p)) A.shade) =
      Gauge.map (algebraMap (AinfC p) (FrameC p)) A.shade := by
    rw [A.lift]
    exact L.field.gauge_fixed _
  have hc e : coeff p ((A.shade e).val i j) ^ p.val =
      coeff p ((A.shade (L.perm e)).val i j) := by
    have he := congrFun h (L.perm e)
    rw [Gauge.shiftMap_apply,Equiv.symm_apply_apply] at he
    have h₁ := congrArg (fun g => g.val i j) he
    change Witt.Frame.frob (algebraMap (AinfC p) _ ((A.shade e).val i j)) =
      algebraMap (AinfC p) (FrameC p) ((A.shade (L.perm e)).val i j) at h₁
    erw [Witt.Frame.frob_algebraMap] at h₁
    exact congrArg (coeff p) (Witt.Frame.algebraMap_injective h₁)
  have hp n : coeff p ((A.shade e).val i j) ^ p.val ^ n =
      coeff p ((A.shade ((L.perm ^ n) e)).val i j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_mul,ih,hc,pow_succ']
      rfl
  have hh := hp (orderOf L.perm)
  rw [pow_orderOf_eq_one] at hh; exact hh

lemma short_library (A : MGL S.n (Adele F) → Anchor L) :
    ∃ Y : Set ((a.star L).String s), Y.Finite ∧
      ∀ x (l : m.Levels) (δ : m.Bases ℤ),
        ∃ y ∈ Y, Tags.String.Box
          (Tags.depth p (Tilt p (Cp p))) (fun _ => Digit.logP p)
          (pose m l δ (A x) (Int.castRingHom _)) y := by
  have := (roots_finite L).fintype
  let f x (e : S.Emb) i j : roots L :=
    ⟨_,shade_roots L (A x) e i j⟩
  let g (δ : m.Bases ℤ) b i j : ZMod p.val := (δ b).val i j
  let U := MGL S.n (Adele F) × m.Levels × m.Bases ℤ
  let code (u : U) := (f u.1,u.2.1,g u.2.2)
  have : Finite m.Levels := by infer_instance
  have : Finite m.Block := by infer_instance
  have : Finite (ZMod p.val) := by infer_instance
  obtain ⟨t,-,ht,he⟩ := (Set.toFinite (Set.range code)).exists_subset_finite_image_eq
    (Set.image_univ (f:=code)).ge
  refine ⟨_,ht.image (fun u => pose m u.2.1 u.2.2 (A u.1) (Int.castRingHom _)), fun x l δ => ?_⟩
  obtain ⟨⟨x',l',δ'⟩,ht',eq⟩ := he.ge (Set.mem_range_self (f:=code) (x,l,δ))
  obtain ⟨hf,h'⟩ := Prod.mk.inj eq
  obtain ⟨hl,hg⟩ : l' = l ∧ g δ' = g δ := Prod.mk.inj h'
  subst l'
  refine ⟨_,⟨_,ht',rfl⟩,short_pose m l L ?_⟩

  rw [map_mul,map_mul]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine funext fun b => Units.ext (Matrix.ext (fun i j => ?_))
    exact congrArg Subtype.val (congrFun (congrFun (congrFun hf.symm b.val.factor) i) j)
  · refine funext fun b => Units.ext (Matrix.ext (fun i j => ?_))
    change coeff p (((δ b).val i j : ℤ) : AinfC p) =
      coeff p (((δ' b).val i j : ℤ) : AinfC p)
    rw [map_intCast,map_intCast]
    let c := ZMod.castHom (R := ball p) (dvd_refl p.val)
    rw [← map_intCast c,← map_intCast c]
    exact congrArg c (congrFun (congrFun (congrFun hg.symm b) i) j)

private def batten (b : S.Silver ℤ) : S.Batten :=
  ⟨b.Λ,b.lo,b.hi,b.basis,b.power⟩

private lemma batten_reads {b : S.Silver ℤ} {f} {x} (h : b.Reads L f x) :
    (batten b).Reads L x := by
  have : f = Int.castRingHom _ := Subsingleton.elim ..
  subst f
  exact ⟨h.span,h.integral,h.full⟩

open MGL
lemma radial [HaveDictionary] [HaveBridge] [HaveRep] [HaveKinematics] :
    Nonempty (a.Radii s m) := by
  let A (p : Nat.Primes) (L : S.Scope p) x := (exists_anchor L x).choose
  refine ⟨⟨fun x p L => m.cling (A p L x).shade,
    fun p L => short_library m L (A p L),fun h v δ t w j k => ?_⟩⟩
  obtain ⟨hi,hc⟩ := cut_of_dial a s t w
  let b := register m v δ (S.dial t w) hi j (period a (S.dial t w) (h*Offset.adel k))
  refine ⟨batten b, show b.Step from register_step .., ?_⟩
  intro p L H ht hI x
  have hp : primePart p (h * Offset.adel k) = primePart p h := by
    rw [map_mul,show primePart p (Offset.adel k) = 1 from rfl,mul_one]
  exact batten_reads L (anchor_reads m v δ (A p L h) (Int.castRingHom _)
    (h*Offset.adel k) (x.offset k) j (by rwa [hp])
    (by rw [hp]; exact (exists_anchor L h).choose_spec H) (hc p L ht hI)
    (toAuto_mul h (Offset.adel k)) rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Sight

namespace OAI.NumberTheory.Langlands.LatticeModifications

theorem haveRadial [HaveDictionary] [HaveBridge] [HaveRep] [HaveKinematics] :
    HaveRadial := ⟨fun _ _ _ => FieldSetup.Sight.radial _⟩

end OAI.NumberTheory.Langlands.LatticeModifications
