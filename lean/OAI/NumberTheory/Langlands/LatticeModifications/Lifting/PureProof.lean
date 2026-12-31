module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.PureAPI.Pure
public import OAI.NumberTheory.Langlands.LawEnvelope
import OAI.NumberTheory.Langlands.Collage.Arrow
import OAI.NumberTheory.Langlands.Law.Joint
import OAI.NumberTheory.Langlands.LawKernel
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Splitting of pure arrows by joining

Proof of `PureAPI`: to split `p : R → P`, join two realizations on the
"doubled" shape. Their arrows are

* `id : P → P`, given by forgetting which of the two layers we're on;
* `p : R → P`.

Purity of `p` shows every ordinary PP subspace on a target-layer vertex
for the first diagram is contained in that for the second. Thus the
target-layer component of a joining is invertible.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac
open ActionA Law Collage.Arrow

section
variable {C H : Ac.{0}} [Abel H] {R P : AF C H}

/-- Kernel lifting implies lifting on image-preimage conditions. -/
theorem lift_cond (p : AT R P) (hp : ∀ {X Y} (u : Mor X Y) (x), P.map u x = 0 →
      ∃ r, p.app X r = x ∧ R.map u r = 0)
    {X Y Z : C} (f : Mor X Y) (g : Mor Z Y) {x}
    (hx : x ∈ (P.map f).pull (P.map g).range) :
    ∃ r, p.app X r = x ∧ r ∈ (R.map f).pull (R.map g).range := by
  have h : P.map f x ∈ (P.map g).range := hx
  obtain ⟨z,hz⟩ := h
  let v := P.map (bip.inl (Y := Z)) x + P.map bip.inr z
  have hv : P.map bip.fst v = x := by
    unfold v
    rw [Mor.map_add, ← Mor.seq_apply, ← Mor.seq_apply, ← P.map_seq, ← P.map_seq]
    simp
  have hv' : P.map bip.snd v = z := by
    unfold v
    rw [Mor.map_add, ← Mor.seq_apply, ← Mor.seq_apply, ← P.map_seq, ← P.map_seq]
    simp
  obtain ⟨r,e,k⟩ := hp ((bip.fst ≫ₐ f) - (bip.snd ≫ₐ g)) v (by simp [hv,hv',hz])
  refine ⟨R.map bip.fst r, ?_, ?_⟩
  · rw [← Mor.seq_apply, p.natural, Mor.seq_apply, e, hv]
  · have eq : R.map f (R.map bip.fst r) = R.map g (R.map bip.snd r) := by
      simpa [sub_eq_zero] using k
    exact ⟨_,eq.symm⟩

variable (p : AT R P) (hp : ∀ {X Y} (u : Mor X Y) (x), P.map u x = 0 →
      ∃ r, p.app X r = x ∧ R.map u r = 0)
include hp

theorem pp_target (Z : C) {Y X : shape C} (f : Mor (tgt Z) Y) (g : Mor X Y) :
    (((forget C).seq P).map f).pull (((forget C).seq P).map g).range ≤
    ((eval p).map f).pull ((eval p).map g).range := by
  intro x hx
  obtain ⟨r,rfl,h⟩ := lift_cond p hp ((forget C).map f) ((forget C).map g) hx
  exact sends_pull_range (toEval p) f g h

end


noncomputable section
variable {A C H : Ac.{0}} [Abel A] [Tensor A] [Measured A]
    [Abel H] [Measured H] {S : ActionA C A} {T : ActionA H A}

omit [Abel A] [Measured A] in
theorem pull_pp (T : ActionA H A) (F : AF C H)
    {X Y Z : C} (f : Mor X Y) (g : Mor Z Y) :
    (T.law.pull F).ppLen f g =
      (len H).sb ((F.map f).pull (F.map g).range) := by
  rw [Length.pull_range, TLaw.ppLen, TLaw.pull_mass, TLaw.pull_rk, TLaw.pull_rk,
    T.law_mass, T.law_rk, T.law_rk, ← F.bipIso_desc, Length.rk_epic_seq _ (F.bipIso _ _).inv_epic]

def foldP (P : ModFun S T) : ModFun (act S) T :=
  (evalMod (ModTrans.id (ModFun.id S))).seq P

variable {R P : ModFun S T} (p : ModTrans R P)

theorem bound_target
    (hp : ∀ {X Y} (u : Mor X Y) (x), P.map u x = 0 →
      ∃ r, p.app X r = x ∧ R.map u r = 0)
    (X : C) :
    KernelBound (act S) (T.law.pull (foldP P).toAF) (T.law.pull (evalMod p).toAF) (tgt X) 0 := by
  intro a _ Y Z f g
  rw [pull_pp, pull_pp, zero_mul, add_zero]
  exact (len H).sb_mono (pp_target p.toAT hp (S X a) f g)

section
omit [Abel A] [Measured A] [Abel H] [Measured H]

variable {D : Ac.{0}} {U : ActionA D A} {i j : ModFun T U}
  (t : ModTrans ((foldP P).seq i) ((evalMod p).seq j))

def srcTrans : ModTrans (P.seq i) (R.seq j) where
  toAT := t.toAT.pre src
  natural_move X a := by
    have h := t.natural_move (src X) a
    change U.map (t.app (src X)) (aid a) ≫ₐ ((R.seq j).move X a).hom =
      ((i.move (P X) a).hom ≫ₐ i.map ((P.move X a).hom ≫ₐ P.map (aid _))) ≫ₐ
        t.app (src (S X a)) at h
    rw [P.map_aid, Mor.seq_aid] at h
    exact h

def tgtTrans : ModTrans (P.seq i) (P.seq j) where
  toAT := t.toAT.pre tgt
  natural_move X a := by
    have h := t.natural_move (tgt X) a
    change U.map (t.app (tgt X)) (aid a) ≫ₐ ((P.seq j).move X a).hom =
      ((i.move (P X) a).hom ≫ₐ i.map ((P.move X a).hom ≫ₐ P.map (aid _))) ≫ₐ
        t.app (tgt (S X a)) at h
    rw [P.map_aid, Mor.seq_aid] at h
    exact h


theorem section_of_joint (iso : ∀ X, (t.app (tgt X)).IsIso) :
    ∃ s : ModTrans (P.seq j) (R.seq j), ∀ X, s.app X ≫ₐ j.map (p.app X) = aid _ := by
  refine ⟨((tgtTrans p t).invert iso).seq (srcTrans p t), fun X => ?_⟩
  have h : (srcTrans p t).app X ≫ₐ j.map (p.app X) = (tgtTrans p t).app X := by
    apply (t.natural (arrow X)).symm.trans
    change i.map (P.map (aid X)) ≫ₐ (tgtTrans p t).app X = (tgtTrans p t).app X
    erw [P.map_aid, i.map_aid, Mor.aid_seq]
  dsimp only [ModTrans.seq, AT.seq]
  erw [Mor.seq_assoc, h]
  exact ModTrans.invert_seq ..

end

end

public theorem pureAPI [EnvelopeAPI] : PureAPI where
  split join _ _ _ _ real _ P p hp := by
    obtain ⟨E,_,_,U,i,j,t,u,_,a,b,k⟩ := joint join real real (foldP P) (evalMod p)
    obtain ⟨s,h⟩ := section_of_joint p t (fun X =>
      iso_of_kernel
        ((a.len_eq _).trans (b.len_eq _).symm)
        ((k (tgt X) 0).mpr (bound_target p hp X)))
    exact ⟨E,_,_,U,j,s,u,b,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting

