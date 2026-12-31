module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallMeadow
public import OAI.NumberTheory.Langlands.SpacePullback

/-! Centered increments under truncation; product formulas. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Ground

variable (G : Ground) {ι κ σ : Type}

lemma meadowSquare {u : ι → σ} {v : κ → σ} (hv : Function.Bijective (Sum.elim u v)) :
    IsPullback (meadow.reindex u (G := G)) (meadow.reindex v)
      (toPt _) (toPt _) := by
  refine isPullback_of_app (Subsingleton.elim ..) ?_ ?_
  · intro A x y h1 h2
    funext k
    obtain ⟨i|i,rfl⟩ := hv.2 k
    · exact congrFun h1 i
    · exact congrFun h2 i
  · intro A x y _
    let e := Equiv.ofBijective _ hv
    let w := Sum.elim x y
    exact ⟨w ∘ e.symm, funext fun i => congrArg w (e.symm_apply_apply (.inl i)),
      funext fun i => congrArg w (e.symm_apply_apply (.inr i))⟩

end Ground
namespace Shape

open Increment

variable {R : Roster} (S : Shape R) {m l : ℕ}
variable (h : (m:ℕ∞) ≤ l) [NeZero m] [NeZero l]

def fullIn : S.Full m → S.Full l :=
  fun x => (x.1,Fin.castLE (by exact_mod_cast h) x.2)

def wingIn : S.Wing m → S.Wing l :=
  fun x => ⟨S.fullIn h x.1,x.2⟩

abbrev Extra (m l : ℕ) := {x : S.Full l // m ≤ x.2.val}

omit [NeZero m] [NeZero l] in
lemma fullIn_bijective : Function.Bijective (Sum.elim (S.fullIn h)
    (Subtype.val : S.Extra m l → _)) := by
  have ne (x) (y : S.Extra m l) : S.fullIn h x ≠ y.1 :=
    fun e => x.2.isLt.not_ge (show m ≤ (S.fullIn h x).2.val from e ▸ y.2)
  constructor
  · rintro (x|x) (y|y) e
    · change (_,_) = (_,_) at e
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Fin.val (congrArg Prod.snd e)
      exact congrArg _ (Prod.ext e1 (Fin.ext e2))
    · exact (ne x y e).elim
    · exact (ne y x e.symm).elim
    · exact congrArg _ (Subtype.ext e)
  · intro x
    rcases lt_or_ge x.2.val m with p|p
    · exact ⟨.inl (x.1,⟨_,p⟩),rfl⟩
    · exact ⟨.inr ⟨x,p⟩,rfl⟩

def extraWing : S.Extra m l → S.Wing l :=
  fun x => ⟨x.1, fun e => (lt_of_lt_of_le (NeZero.pos m) x.2).ne' e.2⟩

omit [NeZero l] in
lemma wingIn_bijective :
    Function.Bijective (Sum.elim (S.wingIn h) (S.extraWing (m := m))) := by
  have gap (x) : (Sum.elim (S.wingIn h) (S.extraWing (m := m)) x).1 =
      Sum.elim (S.fullIn h) Subtype.val (Sum.map Subtype.val id x) := by cases x <;> rfl
  constructor
  · intro x y e
    apply Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩
    apply (S.fullIn_bijective h).1
    rw [← gap, ← gap,e]
  · rintro ⟨x,q⟩
    obtain ⟨y|y,rfl⟩ := (S.fullIn_bijective h).2 x
    · exact ⟨.inl ⟨y,q⟩,rfl⟩
    · exact ⟨.inr y,rfl⟩

variable {S} {A : R.Alg}

lemma good_comp (v : R.meadow (S.Full l) A) :
    Good (v ∘ S.fullIn h) ↔ Good v := by erw [good_iff, good_iff]; rfl

lemma turn_forget (v : R.meadow (S.Full l) A) (p : Good v) :
    (S.forget h).app (turn ⟨_,p⟩) = turn ⟨_, (good_comp h _).mpr p⟩ := by
  refine Matrices.ext_block fun b => Gauge.matrix_injective ?_
  change Gauge.matrix (Matrices.block (Matrices.map _ _) _) = _
  rw [Matrices.block_map, Gauge.matrix_map, matrix_block_turn, matrix_block_turn,
    map_add,map_one]
  congr 1
  refine funext fun e => Matrix.ext fun i j => ?_
  change JetRing.lower h (JetRing.of (raw _ _)) = JetRing.of (raw _ _)
  rw [JetRing.lower_of,JetRing.of_eq_iff]
  intro d hd
  rw [← WittVector.digit_pow, ← WittVector.digit_pow,digit_raw,digit_raw,
    dite_eq_left (by exact_mod_cast lt_of_lt_of_le hd h),dite_eq_left (by exact_mod_cast hd)]
  rfl

local instance {l : ℕ∞} : Group (S.atlas l A) :=
  inferInstanceAs (Group (S.Matrices _))

lemma reed_comm (y : S.atlas l A) :
    (S.reed m).app ((S.forget h).app y) = (S.reed l).app y ∘ S.fullIn h := by
  change decode _ = decode y ∘ _
  obtain ⟨⟨v,p⟩,rfl⟩ := turn_surjective y
  rw [turn_forget h v p, decode_turn, decode_turn]

variable (x : S.atlas l (baseAlg R.k))

lemma reeds_comm (y : S.atlas l A) :
    (reeds ((S.forget h).app x)).app ((S.forget h).app y) = (reeds x).app y ∘ S.fullIn h := by
  simp only [reeds, comp_app, ← reed_comm h]
  congr 1
  let z := (S.atlas l).map (fromBase A)
  have e (y : S.atlas l A) :
      (S.forget h).app (z x⁻¹ * y) =
        (S.atlas m).map (fromBase A) ((S.forget h).app x)⁻¹ * (S.forget h).app y := by
    show Matrices.map _ (_ * _) = _
    erw [map_mul]
    congr 1
    exact ((S.forget h).naturality (fromBase A) x⁻¹).trans
      (congrArg ((S.atlas m).map _) (map_inv (Matrices.map _) _))
  exact (e y).symm


omit [NeZero m] in
lemma reeds_injective :
    Function.Injective ((reeds x).app (A := A)) := by
  have b := (isIso_iff_bijective (shoveIso x).inv).mp inferInstance A
  exact fun _ _ e => b.1 (reed_injective e)

omit [NeZero m] in
lemma reeds_range (v : R.meadow (S.Full l) A) :
    (∃ y, (reeds x).app y = v) ↔ Good v := by
  have b := (isIso_iff_bijective (shoveIso x).inv).mp inferInstance A
  simp only [← reed_range v,reeds,comp_app]
  exact b.2.exists (p := fun y => (S.reed l).app y = v) |>.symm

variable (S)
open Ground.meadow

lemma reedsSquare : IsPullback (S.forget h) (reeds x)
    (reeds ((S.forget h).app x)) (reindex (S.fullIn h)) := by
  refine isPullback_of_app (hom_ext fun _ y => reeds_comm h x y)
    (fun _ _ _ _ e => reeds_injective x e) ?_
  intro A y v e
  have p := (reeds_range ((S.forget h).app x) (v ∘ S.fullIn h)).mp ⟨y,e⟩
  obtain ⟨z,rfl⟩ := (reeds_range x v).mpr ((good_comp h v).mp p)
  exact ⟨z,reeds_injective _ ((reeds_comm h x z).trans e.symm),rfl⟩

def extraMap (m : ℕ) : S.atlas l ⟶ R.meadow (S.Extra m l) :=
  reeds x ≫ reindex Subtype.val

lemma extraSquare : IsPullback (S.forget h) (S.extraMap x m)
    (toPt _) (toPt _) :=
  (S.reedsSquare h x).paste_vert (R.meadowSquare (S.fullIn_bijective h))

lemma wingSquare : IsPullback (S.forget h) (wing x)
    (wing ((S.forget h).app x)) (reindex (S.wingIn h)) := by
  refine IsPullback.of_bot (S.extraSquare h x) ?_
    (R.meadowSquare (S.wingIn_bijective h))
  refine hom_ext fun _ y => ?_
  exact congrArg (fun z => z ∘ Subtype.val) (reeds_comm h x y)

end Shape
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
