module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Delay
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.Tori.Atom

/-! Extra turns in W. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger

open Langlands
open Langlands.ArithmeticShtukas.Pulse Tori Matrix
local notation "mg" => GeneralLinearGroup.map

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {J : Type}
variable (L : S.Ledger J) (l : S.Scope p) (n : J → ℤ)

def extra : MGL S.n (Adele F) :=
  left L.η (fun i => l.v.atom ^ (- L.assign 0 n i))

lemma shifted_later (T : l.Stop J) :
    L.shifted (L.later T n).x = L.extra l n * L.shifted T.x := by
  have h : L.assign 1 (L.later T n).x =
      (fun i => l.v.atom ^ (- L.assign 0 n i)) * L.assign 1 T.x := by
    funext i
    rw [Pi.mul_apply]
    unfold assign later
    cases L.packet i <;> simp
  rw [shifted, h, motion, map_mul, mul_assoc]
  rfl

def columns (w : Place S.E) (σ : S.Emb) (j : Fin S.n) :=
  Idele.eval w (Idele.map σ.toRingHom
    (translate L.η (fun i => l.v.atom ^ (- L.assign 0 n i)) j))

lemma split_extra (w : Place S.E) (σ : S.Emb) :
    mg (Adele.eval w).toRingHom (S.splitAdele (L.extra l n) σ) = dg (L.columns l n w) σ := by
  unfold splitAdele extra
  rw [left_apply]
  change mg _ (mg _ (gdiag _)) = _
  rw [map_gdiag, map_gdiag]
  change _ = gdiag (L.columns l n w σ)
  congr 1
  funext i
  ext
  exact congrArg (Adele.eval w) (Idele.map_val ..).symm


lemma rows_extra {q : Nat.Primes} (v : AbovePrime S.E q) :
    S.rowsAt v (L.extra l n) = dg (L.columns l n v.val.toPlace) := by
  funext σ
  rw [← S.eval_splitAdele, split_extra]

def amount := disp L.η l.perm (L.delay l n)
variable [ReflexLaws]

lemma rows_here (hv : l.v.val.ramIdx ℚ = 1) :
    S.rowsAt l.v (L.extra l n) = dg (powv l.v.pUnit (L.amount l n)) := by
  rw [rows_extra]
  congr 1
  funext σ j
  exact atom_here _ _ _ hv _ _

lemma W_away (hw : S.IsW S.W) {q : Nat.Primes} (hne : q ≠ p) :
    S.Wp q (L.extra l n) = 1 := by
  obtain ⟨u, hu⟩ := FinPlace.p_surjective (K := S.E) q
  obtain ⟨v⟩ : Nonempty (AbovePrime S.E q) := ⟨⟨u, hu⟩⟩
  have h : L.columns l n v.val.toPlace = 1 := by
    funext σ j
    exact atom_away _ _ _ _ (fun θ => l.v.map_atom_finite v θ hne) σ j
  apply glMap_injective (algebraMap _ v.val.Comp) (RingHom.injective _)
  apply mul_left_cancel (a := S.Bv v)
  rw [Wv _ _ hw, rows_extra, h, map_one]
  change S.splitW 1 * _ = _
  simp

lemma W_real (hw : S.IsW S.W) :
    mg Adele.real (S.W (L.extra l n)) = 1 := by
  obtain ⟨v⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace S.E))
  let w := v.toPlace
  let f := GeneralLinearGroup.map (n := S.Main) (Adele.eval w).toRingHom
  let g := L.extra l n
  have h1 : mg (algebraMap ℝ v.toPlace.Comp) (mg Adele.real (S.W g)) =
      f (mg (Adele.map (algebraMap ℚ S.E)) (S.W g)) := by
    ext i j
    exact (Adele.eval_map_rat_infinite v (S.W g i j)).symm
  have h : L.columns l n w = 1 := by
    funext σ j
    exact atom_away _ _ _ _ (fun θ => l.v.map_atom_infinite v θ) σ j
  apply glMap_injective (algebraMap _ v.toPlace.Comp) (RingHom.injective _)
  rw [h1, hw, map_mul, map_mul, map_inv]
  have e : f (S.splitW (S.splitAdele g, S.splitAdele g)) = 1 := by
    dsimp only [f, g]
    rw [map_splitW]
    simp only [split_extra L l n w, h, map_one]
    change S.splitW 1 = _
    rw [map_one]
  rw [e, mul_one, inv_mul_cancel, map_one]

omit [ReflexLaws] in
lemma receipt_later (T : l.Stop J) (d d') :
    L.receipt (L.later T n) d d' =
      S.W (L.extra l n) * L.receipt T d d' := by
  unfold receipt absAdele
  rw [L.shifted_later, (MGL.split_commute _ (L.extra l n)).left_comm, map_mul]
  unfold Rep.oo
  rw [← mul_assoc, GeneralLinearGroup.scalar_commute]
  simp only [mul_assoc]

open Period

lemma period_later (hw : S.IsW S.W) (T : l.Stop J) (d d') :
    (fromAdele (L.receipt (L.later T n) d d')).Gauge
      (fromAdele (L.receipt T d d')) p.val 1 := by
  rw [receipt_later]
  constructor
  · intro q hq hp
    rw [map_one, one_mul]
    let u : Nat.Primes := ⟨q, hq.out⟩
    have h : mg (Adele.padic q) (S.W (L.extra l n)) = 1 :=
      L.W_away l n hw (q := u) (fun e => hp (congrArg Subtype.val e))
    change lat (mg (Adele.padic q) _) = _
    rw [map_mul, h, one_mul]
    rfl
  · rw [Period.trans, map_one, mul_one]
    change _ * (mg Adele.real _)⁻¹⁻¹ = _
    rw [map_mul, L.W_real l n hw, one_mul, inv_inv]
    exact inv_mul_cancel _

def advance := powv (Coil.pTag p).z (L.amount l n)

variable {l} {P : PlaceTower}

lemma advance_band (hw : S.IsW S.W) (hv : l.v.val.ramIdx ℚ = 1)
    (X : P.Lens S.split l.v) (hl : l.τ = P.cast S.split l.v) :
    Fr.rat (S.Wp p (L.extra l n)) =
      l.stripes (S.wd (L.advance l n) (L.advance l n)) := by
  apply mul_left_cancel (a := l.Bf)
  rw [Scope.Wf X hl hw, rows_here _ _ _ hv, splitW_diag, map_gdiag, Scope.stripes_eq,
    ← mul_assoc l.Bf, mul_inv_cancel_left]
  congr 2
  have eq : Units.map X.fr.toMonoidHom l.v.pUnit = (Coil.pTag p).z := by
    ext
    simp [AbovePrime.pUnit, Coil.pTag, Tag.z]
  funext a
  simp only [wd, Part.side_self, advance, powv]
  rw [map_zpow, map_zpow, ← eq]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
