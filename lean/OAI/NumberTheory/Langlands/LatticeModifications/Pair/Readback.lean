module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Pad
public import OAI.NumberTheory.Langlands.AbelBipro
import OAI.NumberTheory.Langlands.TriSum

/-!
# Replication of cone readings

For transmission we must replicate an arrow on several units of a battery.
We show that its reading is multiplied by the number of copies, and
also that parking extra dormant inputs is harmless in the given phase sector.

This is a consequence of direct sums for triangles and cuts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open _root_.CategoryTheory Limits
open scoped Ac

variable {C : TriCat.{0}} (P : Price C) {χ : C → ℂ} (h : IsCharge χ)

/-- We package the signal (a charge on the low cut) and measures of
noise (mass in the two transition windows). -/
def traceCuts (χ : C → ℂ) (X : C) : ℂ × ℝ × ℝ :=
  (χ (P.lower (1/2) X), P.mass (P.upper (1/8) (P.lower (1/2) X)),
    P.mass (P.lower (7/8) (P.upper (1/2) X)))

def readback (χ : C → ℂ) {A B : C.ac} (f : Mor A B) : ℂ × ℝ × ℝ :=
  traceCuts P χ (C.coneObj f.untri)

variable {X Y U V : C}
include h

lemma traceCuts_iso (e : X ≅ Y) : traceCuts P χ X = traceCuts P χ Y :=
  Prod.ext (h.iso (P.lower_iso _ e).some) (Prod.ext
    (P.mass_iso (P.upper_iso _ (P.lower_iso _ e).some).some)
    (P.mass_iso (P.lower_iso _ (P.upper_iso _ e).some).some))

lemma traceCuts_biprod (X Y : C) :
    traceCuts P χ (X ⊞ Y) = traceCuts P χ X + traceCuts P χ Y := by
  obtain ⟨l⟩ := P.lower_biprod (1/2) X Y
  obtain ⟨u⟩ := P.upper_biprod (1/2) X Y
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (h.iso l).trans (h (C.biprod_tri _ _).ext)
  · exact (P.mass_iso ((P.upper_iso _ l).some ≪≫ (P.upper_biprod ..).some)).trans
      (P.mass_biprod ..)
  · exact (P.mass_iso ((P.lower_iso _ u).some ≪≫ (P.lower_biprod ..).some)).trans
      (P.mass_biprod ..)

lemma traceCuts_zero (high : P.High (7/8) X) : traceCuts P χ X = 0 := by
  have z := P.lower_zero (P.high_mono high (show (1:ℝ)/2 ≤ 7/8 by norm_num))
  have z' := (P.cut (1/2) X).high_of_high high
  have m {Y} (z : IsZero Y) : P.mass Y = 0 :=
    (P.mass_iso z.isoZero).trans P.mass_zero
  exact Prod.ext (h.isZero z)
    (Prod.ext (m (P.upper_zero (P.low_zero _ z))) (m (P.lower_zero z'.1)))

lemma traceCuts_tri {f : X ⟶ Y} {g : Y ⟶ V} (t : C.tri f g) :
    traceCuts P χ (C.coneObj f) = traceCuts P χ V := by
  obtain ⟨_,k⟩ := C.coneObj_tri f
  exact traceCuts_iso P h (k.cone_iso t).choose

lemma traceCuts_sum {f : X ⟶ Y} {g : U ⟶ V}
    {W Z : C} (j : W ⟶ Z) (a : W ≅ X ⊞ U) (b : Z ≅ Y ⊞ V)
    (sq : j ≫ b.hom = a.hom ≫ biprod.map f g) :
    traceCuts P χ (C.coneObj j) =
      traceCuts P χ (C.coneObj f) + traceCuts P χ (C.coneObj g) := by
  obtain ⟨r,t⟩ := C.coneObj_tri f
  obtain ⟨s,k⟩ := C.coneObj_tri g
  have : C.tri j (b.hom ≫ biprod.map r s) := by
    refine (t.biprod_map k).of_iso a.symm b.symm (Iso.refl _) ?_ (by simp)
    simpa using congrArg (fun x => a.inv ≫ x ≫ b.inv) sq.symm
  exact (traceCuts_tri P h this).trans (traceCuts_biprod P h _ _)

open scoped ZeroObject

lemma traceCuts_drop (p : U ⟶ X) {i : X ⟶ U} (hi : i ≫ p = 𝟙 X)
    (high : P.High (-1/8) U) (f : X ⟶ Y) :
    traceCuts P χ (C.coneObj (p ≫ f)) = traceCuts P χ (C.coneObj f) := by
  obtain ⟨T,k,t⟩ := C.fiber p
  obtain ⟨r,hr⟩ := t.splits_iff.mpr ⟨i,hi⟩
  obtain ⟨a,ha⟩ := t.iso_biprod hr
  have hT : P.High (-1/8) T := by
    refine P.high_of_orth fun B lo g => ?_
    rw [← Category.id_comp g, ← hr, Category.assoc, P.orth high lo (r ≫ g), comp_zero]
  have h0 : traceCuts P χ (C.coneObj (0 : T ⟶ 0)) = 0 :=
    (traceCuts_tri P h (C.shift_one T).tri).trans
      (traceCuts_zero P h (P.high_shift (C.shift_one T) hT (by norm_num)))
  have : IsIso (biprod.snd : 0 ⊞ Y ⟶ Y) := (C.biprod_tri _ _).iso₂ (isZero_zero _)
  let b := (asIso (biprod.snd : 0 ⊞ Y ⟶ Y)).symm
  have sq : (p ≫ f) ≫ b.hom = a.hom ≫ biprod.map (0 : T ⟶ 0) f := by
    apply (cancel_mono b.inv).mp
    simp [b, ha]
  rw [traceCuts_sum P h _ a b sq, h0, zero_add]

variable {A B D E : C.ac}

lemma readback_drop (p : Mor D A) {i : Mor A D} (hi : i ≫ₐ p = aid A)
    (high : P.High (-1/8) (C.unpack D)) (f : Mor A B) :
    readback P χ (p ≫ₐ f) = readback P χ f :=
  traceCuts_drop P h p.untri (i := i.untri) (congrArg Mor.untri hi) high f.untri

lemma readback_iso {f : Mor A B} {g : Mor D E} (a : IsoA A D) (b : IsoA B E)
    (sq : f ≫ₐ b.hom = a.hom ≫ₐ g) :
    readback P χ f = readback P χ g := by
  obtain ⟨k,t⟩ := C.coneObj_tri f.untri
  refine (traceCuts_tri P h (show C.tri g.untri (b.untri.inv ≫ k) from ?_)).symm
  exact t.of_iso a.untri b.untri (Iso.refl _) (congrArg Mor.untri sq)
    (by rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc])

section

variable {n : ℕ}
omit h

private def pow (n : ℕ) (A : C.ac) : C :=
  C.unpack (bipro fun _ : Fin n => A)

private def proj (A : C.ac) (i : Fin n) : pow n A ⟶ C.unpack A :=
  (bipro.proj _ i).untri

private def lift (f : Fin n → (X ⟶ C.unpack A)) : X ⟶ pow n A :=
  (bipro.lift (X := fun _ => A) fun i => C.packMor (f i)).untri

private lemma proj_ext {f g : X ⟶ pow n A} (eq : ∀ i, f ≫ proj A i = g ≫ proj A i) :
    f = g :=
  bipro.ext_in (A := C.pack X) (X := fun _ : Fin n => A) eq

private lemma lift_proj (f : Fin n → (X ⟶ C.unpack A)) (i) : lift f ≫ proj A i = f i :=
  bipro.lift_proj (X := fun _ => A) (fun i => C.packMor (f i)) _

private def tail (n : ℕ) (A : C.ac) : pow (n+1) A ⟶ pow n A :=
  lift (fun i => proj A i.succ)

private lemma tail_proj (A : C.ac) (i : Fin n) :
    tail n A ≫ proj A i = proj A i.succ := lift_proj _ _

private def peel (n : ℕ) (A : C.ac) : pow (n+1) A ≅ C.unpack A ⊞ pow n A where
  hom := biprod.lift (proj A 0) (tail n A)
  inv := lift (Fin.cons biprod.fst (fun i => biprod.snd ≫ proj A i))
  hom_inv_id := by
    refine proj_ext fun i => ?_
    cases i using Fin.cases <;> simp [lift_proj, tail_proj]
  inv_hom_id := by
    apply biprod.hom_ext
    · simp [lift_proj]
    · simp only [Category.assoc, biprod.lift_snd, Category.id_comp]
      exact proj_ext fun i => by simp [tail_proj, lift_proj]

private def clone (n : ℕ) (f : Mor A B) : pow n A ⟶ pow n B :=
  (bipro.map fun _ : Fin n => f).untri

private lemma clone_proj (f : Mor A B) (i : Fin n) :
    clone n f ≫ proj B i = proj A i ≫ f.untri :=
  bipro.map_proj (fun _ : Fin n => f) i

private lemma clone_sq (n : ℕ) (f : Mor A B) :
    clone (n+1) f ≫ (peel n B).hom =
      (peel n A).hom ≫ biprod.map f.untri (clone n f) := by
  apply biprod.hom_ext
  · simp [peel, clone_proj]
  · simp [peel]
    refine proj_ext fun i => ?_
    rw [Category.assoc, tail_proj, clone_proj, Category.assoc,
      clone_proj, ← Category.assoc, tail_proj]

end

lemma readback_clone {n : ℕ} (hn : 1 ≤ n) (f : Mor A B) :
    readback P χ (bipro.map fun _ : Fin n => f) = n • readback P χ f := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [one_smul]
    exact readback_iso P h (bipro.singleton _ 0) (bipro.singleton _ 0)
      (bipro.map_proj _ 0)
  | succ n _ ih =>
    rw [add_smul, one_smul, add_comm _ (readback P χ f), ← ih]
    exact traceCuts_sum P h _ _ _ (clone_sq n f)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
