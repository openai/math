module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowBasis
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Compass
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Bay
public import OAI.NumberTheory.Langlands.AG.ChowBuild
public import OAI.NumberTheory.Langlands.AG.Functor
import OAI.NumberTheory.Langlands.MeadowOpen
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Motion

/-!
Our raw orientation is precisely the one taking Teich digits of entries.
-/
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open AG Space _root_.CategoryTheory Shape Shape.Increment

variable {R : Roster} {S : Shape R} {l : ℕ}

local notation "M" => R.meadow (S.Full l)

def E {A : R.Alg} : M A ≃ (S.Entry → R.Jet l A) :=
  Equiv.ofBijective (fun v i => JetRing.of (raw v i))
    ⟨fun _ _ h => raw_ext (congrFun h), fun x =>
      let ⟨v,h⟩ := raw_surj x; ⟨v,funext h⟩⟩

lemma natural {A B : R.Alg} (f : A ⟶ B) (v : M A) (i : S.Entry) :
    E ((M).map f v) i = R.jetMap l f (E v i) := by
  change JetRing.of (raw _ _) = JetRing.map _ (JetRing.of _)
  erw [JetRing.map_of, map_raw]
  rfl

def shift : M ×ₛ M ⟶ M where
  app x := E.symm (E x.1 + E x.2)
  naturality f x := by
    apply E.injective
    funext i
    change E (E.symm (E ((M).map f x.1) + E ((M).map f x.2))) i =
      E ((M).map f (E.symm (E x.1 + E x.2))) i
    rw [natural, E.apply_symm_apply, E.apply_symm_apply, Pi.add_apply, Pi.add_apply,
      natural, natural, map_add]

lemma shift_bijective {A : R.Alg} (x : M A) :
    Function.Bijective (fun y => shift.app (x,y)) :=
  (E.trans ((Equiv.addLeft (E x)).trans E.symm)).bijective

def null : pt R.k ⟶ M where
  app _ := E.symm 0
  naturality f _ := by
    apply E.injective
    funext i
    rw [natural, E.apply_symm_apply, E.apply_symm_apply, Pi.zero_apply, Pi.zero_apply, map_zero]

def eye {A : R.Alg} : S.Entry → R.Jet l A :=
  fun ⟨b,_,i,j⟩ => (1 : Matrix (Fin b.count) (Fin b.count) _) i j

def basis : pt R.k ⟶ M where
  app _ := E.symm eye
  naturality f _ := by
    apply E.injective
    funext i
    rw [natural, E.apply_symm_apply, E.apply_symm_apply]
    rcases i with ⟨b,e,j,k⟩
    rw [eye, eye, Matrix.one_apply, Matrix.one_apply]
    split <;> simp

def slide : M ⟶ M := prod.lift (toPt M ≫ basis) (𝟙 M) ≫ shift

instance : IsIso (slide : M ⟶ M) :=
  (Space.isIso_iff_bijective _).mpr fun _ => shift_bijective (E.symm eye)

lemma cast_invariant [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [FlatBasic R.k]
    [R.toGround.Basis] :
    (R.meadowOp (S.Full l)).chain (flatOp slide) = R.meadowOp (S.Full l) := by
  let f : M ×ₛ M ⟶ M ×ₛ M := prod.lift prod.fst shift
  have : IsIso f := by
    rw [Space.isIso_iff_bijective]
    refine fun _ => ⟨?_,?_⟩
    · rintro ⟨x,y⟩ ⟨x',y'⟩ h
      have : x = x' := congrArg Prod.fst h
      subst x'
      have : y = y' := (shift_bijective x).1 (congrArg Prod.snd h)
      rw [this]
    · rintro ⟨x,y⟩
      obtain ⟨z,h⟩ := (shift_bijective x).2 y
      exact ⟨(x,z),Prod.ext rfl h⟩
  have h := (R.meadow_homotopy (S.Full l)).bhomotopy
  refine stationary h h.rep f rfl slide null basis (hom_ext fun _ x => Prod.ext rfl ?_) rfl _
  change E.symm (E (E.symm 0) + E x) = x
  rw [E.apply_symm_apply, zero_add, E.symm_apply_apply]

/-- Ambient orientation in actual coordinates of matrix entries. -/
lemma atlas_dial [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [FlatBasic R.k]
    [R.toGround.Basis] [NeZero l] :
    Dial S l := by
  have h : OpenImm (S.reed l) := reed_open.2
  refine ⟨S.reed l ≫ slide,h.comp (.of_isIso _),?_,?_⟩
  · intro A x b e i j n
    let d : S.Entry := ⟨b,e,i,j⟩
    let y := (S.reed l).app x
    let z := slide.app y
    have k : E z = eye + E y := by
      change E (E.symm (E (E.symm eye) + E y)) = _
      rw [E.apply_symm_apply, E.apply_symm_apply]
    have bq := matrix_block_turn ⟨_,good_decode x⟩ b
    erw [turn_decode] at bq
    have kj : Gauge.matrix (Matrices.block x b) e i j = JetRing.of (raw z d) := by
      rw [bq]
      exact (congrFun k d).symm
    erw [kj, JetRing.coeff_of, ← WittVector.digit_pow, digit_raw, dite_eq_left n.isLt]
    rfl
  · have meadow := (R.meadow_homotopy (S.Full l)).rep
    have flat := h.bsmooth.flat
    have auto := (BSmooth.iso (slide : M ⟶ M)).flat
    change (R.meadowOp _).chain (flatOp (S.reed l)) =
      (R.meadowOp _).chain (flatOp (S.reed l ≫ slide))
    rw [← flatOp_thenAs auto flat rfl,
      ← Op.chain_assoc _ _ _ meadow auto.rep flat.rep, cast_invariant]

public theorem compass [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [FlatBasic R.k]
    [R.toGround.Basis] [Brooke.Bay R] [ChartedAPI R.k] [ChartChow R.k]
    [ChartChowAPI R.k] [EtaleModelAPI R.k] [QPFlatAPI R.k] :
    Compass S where
  point := by
    have h := (BSmooth.iso (𝟙 (pt R.k))).flat
    rw [show (𝟙 (pt R.k)) = toPt _ from Subsingleton.elim ..] at h
    exact ((QPFlatAPI.flat_pt _ _).mp h).1
  finite _ := by infer_instance
  matrix := Brooke.Bay.raw S
  dial _ := atlas_dial
  parameter := Brooke.Bay.line
  parameter_dial := by
    let e : R.line ≅ R.meadow Unit :=
      ⟨⟨fun x _ => x, fun _ _ => rfl⟩,⟨fun x => x (), fun _ _ => rfl⟩, rfl, rfl⟩
    have h (i : R.line ≅ R.meadow Unit) := OpenImm.of_isIso i.hom
    exact h e
  meadow _ := ⟨(Ground.Basis.ordinary _).flat, Ground.Basis.core_equiv _, R.meadowFlat_app _⟩
  good := PerfectQP.good
  product := PerfectQP.prod
  bflat _ hf := hf.bsmooth.flat
  chart _ hf hy := (hf.domain.bsmooth hy hf.etale).flat

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
