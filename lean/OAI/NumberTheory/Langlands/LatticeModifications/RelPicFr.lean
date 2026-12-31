module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fr
public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.RelPicExt
public import OAI.NumberTheory.Langlands.AG.FrobLine

/-! # Frobenius scaling of relative Picard -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG CategoryTheory
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
    {k : Type} [CommRing k] [ZeroCast k p]
    {X : Space k} {G : GD X} {s : GhostSystem p G n}

namespace SemiCorr
variable {E F F' : EQC G} {i : ℤ}

def zeroMap (p : ℕ) [Fact p.Prime] {A : Type} [CommRing A] [ZeroCast A p]
    [PerfectRing A p] (M : ModuleCat.{0} A) : M →ₛₗ[pfrobPow A p 0] M where
  toFun := id
  map_add' _ _ := rfl
  map_smul' _ _ := by simp

def zero (p : ℕ) [Fact p.Prime] [ZeroCast k p] (E : EQC G) :
    SemiCorr p 0 E E where
  app x := zeroMap p _
  bc x := by
    intro P _ _ f
    exact ⟨⟨f.toAddHom,fun a m => by simp⟩,
      fun _ => rfl,fun _ h => LinearMap.ext h⟩
  map _ _ _ := rfl
  act _ _ := rfl

lemma triple (p : ℕ) [Fact p.Prime] {A : Type} [CommRing A]
    [ZeroCast A p] [PerfectRing A p] (i : ℤ) :
    RingHomCompTriple (pfrobPow A p i) (pfrob A p) (pfrobPow A p (i+1)) :=
  ⟨RingHom.ext fun _ => (pfrobPow_succ ..).symm⟩

attribute [local instance] triple

def succ (c : SemiCorr p i E F) :
    SemiCorr p (i+1) E ((EQC.frobPull p G).obj F) where
  app x := (F.val.toFrobPull p x).comp (c.app x)
  bc x := (F.val.isBC_toFrobPull p x).comp (c.bc x)
  map φ e _ := (F.val.toFrobPull_map p φ e _).symm.trans (congrArg _ (c.map ..))
  act h _ := (F.toFrobPull_act p h _).symm.trans (congrArg _ (c.act ..))

variable [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr]

lemma compare (c : SemiCorr p i E F) (d : SemiCorr p i E F') :
    Nonempty (F ≅ F') := by
  let cmp {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :=
    (c.bc x).compare (d.bc x)
  have eq {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) (v) :
      (cmp x).toLinearMap (c.app x v) = d.app x v :=
    IsBC.compare_apply ..
  suffices ∃ f : F ⟶ F', ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : X A) v,
      f.hom.app x v = cmp x v by
    obtain ⟨f,hf⟩ := this
    have : IsIso f := EQC.isIso_of_perfect p f fun A _ x =>
      by
        have e : f.hom.app x = cmp x := funext (hf A x)
        rw [e]
        exact (cmp x).bijective
    exact ⟨asIso f⟩
  refine EQC.exists_perfectHom (E:=F) (F:=F') p
      (fun x => (cmp x).toLinearMap) ?_ ?_
  · intro _ _ _ _ x y φ e v
    induction v using (c.bc x).inductionOn with
    | mem v => rw [eq,c.map,d.map,eq]
    | add v w hv hw => simp only [QC.map_add',map_add,hv,hw]
    | smul a v hv => simp only [QC.map_smul',map_smul,hv]
  · intro _ _ x y _ h v
    induction v using (c.bc x).inductionOn with
    | mem v => rw [eq,c.act,d.act,eq]
    | add v w hv hw => simp only [map_add,hv,hw]
    | smul a v hv => simp only [map_smul,hv]

omit [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr] in
lemma extend {L : ELine G} (c : SemiCorr p i E L.sheaf) (d : ℕ) :
    ∃ N : ELine G, Nonempty (SemiCorr p (i+d) E N.sheaf) ∧ N.cls = p^d • L.cls := by
  induction d with
  | zero => simpa using (show ∃ N : ELine G,
      Nonempty (SemiCorr p i E N.sheaf) ∧ N.cls = L.cls from ⟨L,⟨c⟩,rfl⟩)
  | succ d ih =>
    obtain ⟨N,⟨c'⟩,h⟩ := ih
    rw [Nat.cast_succ, ← add_assoc]
    exact ⟨N.frobPull p,⟨c'.succ⟩,by rw [ELine.cls_frobPull,h,← mul_smul,pow_succ']⟩

lemma rel_class (L M : ELine G) (c : SemiCorr p i L.sheaf M.sheaf) :
    (1 : ℚ) ⊗ₜ[ℤ] M.cls = ((p : ℚ)^i) • ((1 : ℚ) ⊗ₜ[ℤ] L.cls) := by
  obtain ⟨a,b,hab⟩ : ∃ a b : ℕ, i + a = b :=
    ⟨(-i).toNat,i.toNat,by omega⟩
  obtain ⟨N,⟨f⟩,hf⟩ := c.extend a
  obtain ⟨P,⟨g⟩,hg⟩ := extend (L:=L) (zero p _) b
  rw [hab] at f
  rw [zero_add] at g
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  apply smul_right_injective _ (pow_ne_zero a hp)
  beta_reduce
  rw [← mul_smul,mul_comm,← zpow_natCast,← zpow_add₀ hp,hab,zpow_natCast,zpow_natCast]
  have eq : p^a • M.cls = p^b • L.cls := by
    rw [← hf, ← hg]
    exact ELine.cls_eq (f.compare g).some
  rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  have h := congrArg ((TensorProduct.mk ℤ _ _) (1 : ℚ)) eq
  rw [map_nsmul,map_nsmul] at h
  exact h

end SemiCorr

namespace GhostSystem.Lat

variable [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr]
    [RelPicAPI p k] {L M : s.Lat}

lemma Down.relPic_one (h : L.Down 1 M) :
    L.relPic M = (1 : ℚ) ⊗ₜ[ℤ] (ELine.mk (L.quot _ h.le) h.hasRank).cls :=
  by rw [h.relPic, EQC.det_one]; rfl

lemma Near.relPic_fr (h : L.Near M) (i : ℤ) :
    (L.fr i).relPic (M.fr i) = ((p : ℚ)^i) • L.relPic M := by
  refine RelPicAPI.resolve h fun u w => ?_
  rw [(h.fr i).pull_relPic u, map_smul, h.pull_relPic u]
  refine w.relPic_map (Lat.fr · i) (((p : ℚ)^i) • LinearMap.id)
    (fun d => d.fr i) ?_
  intro P Q d
  rw [(d.fr i).relPic_one,d.relPic_one]
  exact SemiCorr.rel_class _ _ (P.frCorr Q i d.le)

end GhostSystem.Lat
end OAI.NumberTheory.Langlands.LatticeModifications
