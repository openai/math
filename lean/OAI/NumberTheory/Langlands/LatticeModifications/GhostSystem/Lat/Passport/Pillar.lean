module

public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Across
public import OAI.NumberTheory.Langlands.LatticeModifications.LatCoset
public import OAI.NumberTheory.Langlands.AG.Coin
import OAI.NumberTheory.Langlands.HasRankExact

/-! # A coin model for a quotient-cell passport -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Passport

open CategoryTheory AG

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
    {k : Type} [CommRing k] [ZeroCast k p]
    {X Y Z : Space k}
    {G : GD X} {s : GhostSystem p G n}
    {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    {L M : s.Lat} {f : Y ⟶ X} {H : GD Y} {g : Z ⟶ Y} {I : GD Z}
    {D : Fin n → Prop} [DecidablePred D]

structure Pillar (P : Passport L M f H) (G' : GD.Map I H g) (C : I.Coin {i // D i}) where
  frame {A : CommAlgCat.{0} k} [PerfectRing A p] (x : Z A) : MatUnit n (Ghost p A)
  top {A : CommAlgCat.{0} k} [PerfectRing A p] (x : Z A) :
    L.atPt (f.app (g.app x)) = Lat.ofFrame (frame x)
  erase {A : CommAlgCat.{0} k} [PerfectRing A p] (x : Z A) (i) (h : ¬ D i) :
    (frame x).val.col i ∈ (M.atPt (f.app (g.app x))).sub
  map {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
      (φ : A ⟶ B) (x : Z A) :
    MatUnit.map (Ghost.map φ.hom.toRingHom) (frame x) = frame (Z.map φ x)
  move {A : CommAlgCat.{0} k} [PerfectRing A p] {x y : Z A} {a} (e : I.Edge a x y) :
    ∃ r b, P.rep (G'.arr.app a) r ∧
      r * frame x = frame y * MatUnit.map (algebraMap (WittVector p A) _) b ∧
      ∀ i j, C.mat a i j = WittVector.constantCoeff (b.val i.val j.val)

namespace Pillar
variable {P : Passport L M f H} {G' : GD.Map I H g} {C : I.Coin {i // D i}} (T : P.Pillar G' C)

def stack (x : Z A) :
    (Fin n → WittVector p A) →ₗ[WittVector p A] (L.atPt (f.app (g.app x))).sub :=
  (Columns.build _ (T.frame x)).codRestrict _ (fun v => by rw [T.top]; exact Columns.build_mem ..)

lemma stack_surjective (x : Z A) : Function.Surjective (T.stack x) := by
  rintro ⟨v,h⟩
  rw [T.top] at h
  obtain ⟨w,e⟩ := h
  exact ⟨w,Subtype.ext e⟩

variable [PerfectRing k p] [PerfectLocal p X] (h : M ≤ L)

def val (x : Z A) (i : Fin n) : (L.cell M h).obj (f.app (g.app x)) :=
  L.proj M h _ (T.stack x (Pi.single i 1))

def vec (x : Z A) :
    ({i // D i} → A) →ₗ[A] (L.cell M h).obj (f.app (g.app x)) :=
  ∑ i, (LinearMap.proj i).smulRight (T.val h x i.val)

lemma vec_apply (x : Z A) (w) :
    T.vec h x w = ∑ i, w i • T.val h x i.val := by simp [vec]

lemma vec_single (x : Z A) (i) :
    T.vec h x (Pi.single i 1) = T.val h x i.val := by
  simp [vec_apply, Pi.single_apply]

lemma val_erase (x : Z A) (i) (hi : ¬ D i) : T.val h x i = 0 := by
  apply proj_zero
  change Columns.build _ _ _ ∈ _
  rw [Columns.build_single]
  exact T.erase x i hi

lemma vec_proj (x : Z A) (w : Fin n → WittVector p A) :
    T.vec h x (fun i => WittVector.constantCoeff (w i.val)) = L.proj M h _ (T.stack x w) := by
  have e : w = ∑ i, w i • Pi.single i (1 : WittVector p A) := by
    ext i : 1
    simp [Pi.single_apply]
  conv_rhs => rw [e]
  simp only [vec_apply, map_sum, map_smul, map_smulₛₗ]
  change _ = ∑ i, WittVector.constantCoeff (w i) • T.val h x i
  conv_rhs => rw [← Fintype.sum_subtype_add_sum_subtype D]
  symm
  rw [add_eq_left]
  exact Finset.sum_eq_zero fun i _ => by rw [T.val_erase h x _ i.property,smul_zero]

lemma surjective (x : Z A) : Function.Surjective (T.vec h x) := by
  intro z
  obtain ⟨v,rfl⟩ := L.surj_proj M h _ z
  obtain ⟨w,rfl⟩ := T.stack_surjective _ v
  exact ⟨_, T.vec_proj ..⟩

lemma map_val (φ : A ⟶ B) {x : Z A} (i) :
    (L.cell M h).map φ
      (by rw [← f.naturality, ← g.naturality]) (T.val h x i) = T.val h (Z.map φ x) i := by
  rw [val,map_proj,val]
  congr 1
  apply Subtype.ext
  funext r
  rw [base_val]
  change Ghost.map _ (Columns.build _ _ _ r) = Columns.build _ _ _ r
  rw [Columns.build_single,Columns.build_single, ← T.map]
  rfl

lemma map_vec (φ : A ⟶ B) {x : Z A} (w) :
    (L.cell M h).map φ
      (by rw [← f.naturality, ← g.naturality]) (T.vec h x w) =
      T.vec h (Z.map φ x) (φ.hom ∘ w) := by
  simp only [vec_apply, ← QC.mapL_apply, map_sum, map_smulₛₗ]
  simp only [QC.mapL_apply, map_val]
  rfl

variable [PerfectLocal p Y] [PerfectLocal p H.arr]

lemma act_val {x y : Z A} {a} (e : I.Edge a x y) (j : {i // D i}) :
    (P.descend h).act (e.push G') (T.val h x j.val) =
      T.vec h y (fun i => C.mat a i j) := by
  obtain ⟨r,b,hr,m,c⟩ := T.move e
  have bcol (i : {i // D i}) : C.mat a i j =
      WittVector.constantCoeff (Columns.lin b (Pi.single j.val 1) i.val) := by
    simp [c,Columns.lin_apply,Matrix.mulVec_single]
  rw [funext bcol, T.vec_proj, val, act_proj _ _ _ hr]
  congr 1
  apply Subtype.ext
  change MatUnit.aut r (Columns.build _ _ _) = Columns.build _ _ _
  rw [← Columns.build_mul_map]
  erw [← m]
  rw [MatUnit.aut_apply,Columns.build_apply,Columns.build_apply,Matrix.mulVec_mulVec]
  rfl

lemma act_vec {x y : Z A} {a} (e : I.Edge a x y) (w) :
    (P.descend h).act (e.push G') (T.vec h x w) =
      T.vec h y ((C.mat a).mulVec w) := by
  let u : (L.cell M h).obj (f.app (g.app x)) →ₗ[A] (L.cell M h).obj (f.app (g.app y)) :=
    (P.descend h).act (e.push G')
  have hm (j : {i // D i}) : u (T.val h x j.val) = T.vec h y (fun i => C.mat a i j) :=
    T.act_val h e j
  change u _ = _
  rw [T.vec_apply,map_sum]
  simp only [map_smul,hm]
  simp only [← map_smul (T.vec h y), ← map_sum]
  congr 1
  funext i
  simp [Matrix.mulVec,dotProduct,mul_comm]

variable [PerfectLocal p Z] [PerfectLocal p I.arr]

include T in
lemma nonempty_iso (r : (L.cell M h).HasRank (Fintype.card {i // D i})) :
    Nonempty (C.eqc ≅ (EQC.pull G').obj (P.descend h)) := by
  obtain ⟨e,he⟩ := EQC.exists_perfectHom (E := C.eqc)
    (F := (EQC.pull G').obj (P.descend h)) p (T.vec h)
    (fun φ ex w => by cases ex; exact (T.map_vec h φ w).symm)
    (fun _ _ _ _ _ s w => (T.act_vec h s w).symm)
  have : IsIso e := by
    apply EQC.isIso_of_perfect p
    intro A _ x
    rw [funext (he A x)]
    exact ⟨(C.hasRank x).injective_of_surjective (r _) (T.surjective h x), T.surjective h x⟩
  exact ⟨asIso e⟩

end Pillar

end OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Passport
