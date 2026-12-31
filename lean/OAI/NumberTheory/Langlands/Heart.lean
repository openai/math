module

public import OAI.NumberTheory.Langlands.HeartDef
public import OAI.NumberTheory.Langlands.IsAbelian
public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.Freyd
import OAI.NumberTheory.Langlands.PriceSector

/-!
# The abelian heart
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits
open scoped Ac

variable {C : TriCat.{0}}

namespace Cuts

variable {P : Cuts C} {p : ℝ} {X Y Z : P.heart p} {f : Mor X Y} {g : Mor Y Z}

lemma shortA (t : C.tri f.unheart g.unheart) : ShortA f g where
  zero := t.comp
  kernel W k h := by
    obtain ⟨a,e⟩ := t.lift (k := k.unheart) h
    exact ⟨.heart a, e, fun _ eq =>
      Mor.unheart_inj (P.lift_ext t Z.2.2 W.2.1 ((congrArg Mor.unheart eq).trans e.symm))⟩
  cokernel W k h := by
    obtain ⟨a,e⟩ := t.desc (k := k.unheart) h
    exact ⟨.heart a, e, fun _ eq =>
      Mor.unheart_inj (P.desc_ext t X.2.1 W.2.2 ((congrArg Mor.unheart eq).trans e.symm))⟩

/-- Factorization into epi followed by mono via truncating the cone. -/
lemma heart_factor (f : Mor X Y) :
    ∃ (K I Q : P.heart p) (k : Mor K X) (a : Mor X I) (b : Mor I Y) (q : Mor Y Q),
      a ≫ₐ b = f ∧ C.tri k.unheart a.unheart ∧ C.tri b.unheart q.unheart := by
  obtain ⟨Z,g,t⟩ := C.cone f.unheart
  have hZ := P.high_right t.ext Y.2.1 X.2.1 (by linarith)

  have u := P.cut (p+1) Z
  obtain ⟨_,j,s⟩ := u.ext
  obtain ⟨I,b,r⟩ := C.fiber (g ≫ j)
  obtain ⟨a,_,h,e,_⟩ := t.coct s r
  obtain ⟨K,o⟩ := C.exists_loop (P.upper (p+1) Z)
  obtain ⟨k,v⟩ := h.rot' o
  have hk := (P.high_susp o).mp u.high
  have hi := P.high_right v.ext X.2.1 hk (by linarith)
  have li := P.low_left r.ext Y.2.2 u.low (by linarith)
  have lk := P.low_left v.ext X.2.2 li (by linarith)
  exact ⟨⟨K,hk,lk⟩, ⟨I,hi,li⟩, ⟨_,u.high_B hZ,u.low⟩,
    .heart k, .heart a, .heart b, .heart (g ≫ j), e,v,r⟩

lemma heart_isAbelian (P : Cuts C) (p : ℝ) : (P.heart p).IsAbelian := by
  intro X Y f
  obtain ⟨_,_,_,_,_,_,_,e,t,r⟩ := heart_factor f
  exact ⟨_,_,_,_,_,_,_,e,shortA t,shortA r⟩

instance heartAbel (P : Cuts C) (p : ℝ) : Abel (P.heart p) :=
  Ac.IsAbelian.abel (P.heart_isAbelian p)

lemma shortExact_iff : ShortExactA f g ↔ C.tri f.unheart g.unheart := by
  rw [← shortA_iff]
  refine ⟨fun h => ?_, shortA⟩
  obtain ⟨K,I,Q,k,a,b,q,e,t,r⟩ := heart_factor f
  have s := shortA r
  have z : b ≫ₐ g = 0 := (shortA t).coker.cancel (by
    rw [← Mor.seq_assoc, e, h.zero, Mor.seq_zero])
  obtain ⟨u,hu⟩ := (h.kernel b z).exists
  obtain ⟨v,hv⟩ := (s.cokernel g z).exists
  obtain ⟨w,hw⟩ := (h.cokernel q (by rw [← e, Mor.seq_assoc, s.zero, Mor.seq_zero])).exists
  let l : IsoA I X := ⟨u,a,
    s.ker.cancel (by rw [Mor.seq_assoc,e,hu,Mor.aid_seq]),
    h.ker.cancel (by rw [Mor.seq_assoc,hu,e,Mor.aid_seq])⟩
  let n : IsoA Q Z := ⟨v,w,
    s.coker.cancel (by rw [← Mor.seq_assoc,hv,hw,Mor.seq_aid]),
    h.coker.cancel (by rw [← Mor.seq_assoc,hw,hv,Mor.seq_aid])⟩
  refine r.of_iso l.unheart (.refl _) n.unheart ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id]
    exact congrArg Mor.unheart hu.symm
  · rw [Iso.refl_hom, Category.id_comp]
    exact congrArg Mor.unheart hv

end Cuts

namespace Price

open scoped ZeroObject

variable (P : Price C)

/-- The half-plane length function. -/
def sine (p : ℝ) : Length (P.heart p) ℝ where
  toFun X := turnIm p (P.Z X.1)
  zero := by
    change turnIm p (P.Z 0) = 0
    rw [P.Z_zero (isZero_zero C), turnIm_zero]
  add h := by rw [P.add (Cuts.shortExact_iff.mp h).ext, turnIm_add]
  nonneg X := P.turnIm_nonneg X.2

lemma sine_apply (p : ℝ) (X : P.heart p) :
    P.sine p X = turnIm p (P.Z X.1) := by rfl

end Price
end OAI.NumberTheory.Langlands
