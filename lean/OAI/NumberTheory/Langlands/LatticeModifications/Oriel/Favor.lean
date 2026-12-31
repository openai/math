module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.CacheAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Debt
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Afford a corner from an exact riding license -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open Supply PIT Emission Hold Cuisine Flight _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face}

variable {ι : Type} {C D : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]
  (F : C ⥤ D) (s : Sky ι D E) (c : Rider x U m Y)

structure Favor where
  ready : c.Ready
  Z : AF c.G E
  scales : Z.Scales 1
  X {v} : c.Here v → C
  e {v} (h : c.Here v) : IsoA (s.val 0 (F.obj (X h))) (Z (c.val v))
  bright {v} (h : c.Here v) : s.Bright (F.obj (X h))
  move {v w} (p : c.Here v) (q : c.Here w) (f : c.hedge.Arrow v w) :
    ∃ a : X p ⟶ X q, s.map 0 (F.map a) ≫ₐ (e q).hom =
      (e p).hom ≫ₐ Z.map (c.map f.shoot) ∧
      (c.Vacuum f.shoot → IsIso a)

namespace Favor

abbrev sun : Sun C D ι E E := ⟨F,s,AF.id E⟩

variable {F s c} (w : Favor F s c)


def lens (a b) : Hold.Lens c (sun F s) w.Z (Hold.Band c a b) where
  bib p := ⟨w.X p.1,(w.e p.1).hom,(w.e p.1).hom_monic⟩
  bright p := w.bright p.1
  ride p q := w.move p.1 q.1

variable {v} (p : c.Here v)

lemma ector : Ector c (sun F s) w.Z (A := w.X p) (w.e p).hom where
  monic := (w.e p).hom_monic
  nearly _ _ q _ pos := by
    refine ⟨w.lens _ _, ⟨𝟙 _, fun u _ => ?_, ?_⟩, ?_⟩
    · change (s.map u (F.map (𝟙 (w.X p)))).Monic
      rw [F.map_id]
      exact (sun F s).into u (Iso.refl (F.obj (w.X p))) |>.hom_monic
    · change (sun F s).map (𝟙 (w.X p)) ≫ₐ (w.e p).hom = _
      rw [Sun.map_id,Mor.aid_seq]
    · exact ((len E).iso (w.e q)).symm.le.trans (le_add_of_nonneg_right pos.le)

theorem grants [Hold.API] {b} (rank : Ranks U v b)
    (A : Sb (s.val 0 (F.obj (w.X p))))
    (r : Slab U c.p) (g : r.GoodAt c.st (c.width v))
    (pay : ∀ {y}, Swell c.M c.st (c.width v) (c.base v) y (m.mark Y) b →
      (w.e p).hom.push A = w.Z.sub (r.k (c.width v) (c.base v)) ∧
      (len _).sb (r.k (c.width v) (c.base v)) = b * r.pay (c.width v)) :
    Affordable s F (w.X p) A := by
  intro path src T tgt q ker
  have due := Hold.API.single w.ready p rank
  obtain ⟨_,sw⟩ := due.swell
  obtain ⟨e,d⟩ := pay sw


  refine due.relates (r := sun F s) g (AF.scales_id _) zero_lt_one w.scales path
    src tgt (w.ector p) ?_ ?_
  · change w.Z.sub _ ≤ ((w.e p).hom ≫ₐ w.Z.map (aid _)).push
      ((AF.id _).sub (s.map 0 q).ker)
    rw [AF.map_aid,Mor.seq_aid,AF.id_sub,ker]
    exact e.ge
  · have eq : (len E).sb A = b * r.pay (c.width v) := by
      rw [← Length.sb_push_monic _ (w.e p).hom_monic,e,w.scales.sb_mul,one_mul]
      exact d
    rw [eq, div_one, one_mul]
    exact (sub_add_cancel _ _).ge


end Favor
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
