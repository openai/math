module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Stage
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Facts
public import OAI.NumberTheory.Transcendence.MixedTate.MT.Scene

/-!
# The adjacent extension is Kummer
-/

@[expose] public section
noncomputable section

open CategoryTheory Pretriangulated Triangulated Limits MonoidalCategory Preadditive

namespace OAI.NumberTheory.Transcendence.DAgm

open MixedTate.MT MixedTate.DAK

variable {k : Type} [Field k]

lemma conePair {A B : Cell (SmFT k)} (f : A ⟶ B) :
    TPair ((Q k).map f) ((Q k).map (Cell.inCone f)) :=
  ⟨_, triangle_distinguished f⟩

abbrev kummerObject (u : kˣ) : DAgm k :=
  ((Q k).obj (Cell.cone (kummer u)))⟦(-1:ℤ)⟧

def minusLIso (k : Type) [Field k] : ((Q k).obj (L k))⟦(-1:ℤ)⟧ ≅ Qpos k 1 :=
  (Q k).mapIso (tateOneIso k).symm

def plusLIso (k : Type) [Field k] : (Qpos k 1)⟦(1:ℤ)⟧ ≅ (Q k).obj (L k) :=
  (shiftFunctor _ _).mapIso (minusLIso k).symm ≪≫
    ((shiftFunctorAdd _ (-1:ℤ) 1).app ((Q k).obj (L k))).symm ≪≫ (shiftFunctorZero _ ℤ).app _

lemma kummerVert (u : kˣ) :
    TVert (Qpos k 1) (kummerObject u) (Qpos k 0) :=
  (coneVert (kummer u)).left.left.transport (minusLIso k) (Iso.refl _) (Iso.refl _)

lemma kummer_isMT (u : kˣ) : (kummerObject u).IsMT :=
  (IsMT.line 1).ext (IsMT.line 0) (kummerVert u)

lemma kummer_one : (Q k).map (kummer 1) = 0 := by
  rw [kummer_def, (Q k).map_comp]
  exact (conePair _).zero

variable [CharZero k] [FieldFacts]

lemma kummer_mul (a b : kˣ) :
    (Q k).map (kummer (a*b)) = (Q k).map (kummer a) + (Q k).map (kummer b) := by
  have hz := kummer_one (k:=k)
  unfold kummer at *
  rw [← SmFT.torusPt_mul, Cell.singleMap_comp, (Q k).map_comp, (Q k).map_comp, FieldFacts.torusMul]
  rw [comp_sub, comp_add, sub_comp, add_comp]
  simp only [← (Q k).map_comp, ← Cell.singleMap_comp, SmFT.pair_fst, SmFT.pair_snd]
  rw [← Category.assoc]
  have e : SmFT.pair (SmFT.torusPt a) (SmFT.torusPt b) ≫ SmFT.toBase _ = 𝟙 _ := by subsingleton
  erw [e, Category.id_comp, hz, sub_zero]

lemma kummer_pow (a : kˣ) (n : ℕ) : (Q k).map (kummer (a^n)) = n • (Q k).map (kummer a) := by
  induction n with
  | zero => rw [pow_zero, kummer_one, zero_smul]
  | succ n ih => rw [pow_succ, kummer_mul, ih, succ_nsmul]

lemma kummer_torsion (a : kˣ) (h : IsOfFinOrder a) : (Q k).map (kummer a) = 0 := by
  obtain ⟨n, hn, e⟩ := h.exists_pow_eq_one
  have nz : (n:ℚ) ≠ 0 := by positivity
  apply (smul_eq_zero_iff_right nz).mp
  rw [Nat.cast_smul_eq_nsmul, ← kummer_pow, e, kummer_one]

lemma adjacent {M} (t : TVert (Qpos k 1) M (Qpos k 0)) :
    ∃ u : kˣ, Nonempty (M ≅ kummerObject u) ∧
      (IsOfFinOrder u → Nonempty (M ≅ Qpos k 1 ⊞ Qpos k 0)) := by
  obtain ⟨i, p, d, ht⟩ := t
  obtain ⟨q, hq, u, h⟩ : ∃ q : ℚ, q ≠ 0 ∧ ∃ u : kˣ,
      d ≫ (plusLIso k).hom = (q • 𝟙 (Qpos k 0)) ≫ (Q k).map (kummer u) := by
    obtain ⟨q, u, h⟩ := FieldFacts.kummer_span (d ≫ (plusLIso k).hom)
    by_cases z : q = 0
    · exact ⟨1, one_ne_zero, 1, by erw [h, z, zero_smul, kummer_one, comp_zero]⟩
    · exact ⟨q, z, u, by erw [h, Linear.smul_comp, Category.id_comp]⟩
  have := isIso_scalar (Qpos k 0) q hq
  have pd : TPair p d := ⟨_, rot_of_distTriang _ ht⟩
  obtain ⟨_, ku⟩ := (conePair (kummer u)).left
  refine ⟨u, pd.fiber_iso ku (asIso (q • 𝟙 (Qpos k 0))) (plusLIso k) h, fun s => ?_⟩
  have z : d = 0 := by
    rw [← cancel_mono (plusLIso k).hom, h, kummer_torsion u s, comp_zero, zero_comp]
  exact ⟨(exists_iso_binaryBiproduct_of_distTriang _ ht z).choose⟩

end OAI.NumberTheory.Transcendence.DAgm
