module

public import OAI.NumberTheory.Langlands.LatticeModifications.OneEffective
public import OAI.NumberTheory.Langlands.AG.GD.LinearKernel
public import OAI.NumberTheory.Langlands.AG.QC.QSum
public import OAI.NumberTheory.Langlands.AG.QC.HomObj
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetLevels

/-! # Effective descent at finite jet levels -/

public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.isoJet
open AG Space QC

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E]
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
  {r : ℕ}

variable (p k n)

omit [Finite E] in
lemma rankQ (i : E) : (Q p k n i).HasRank n :=
  (lat.hasRank_red ..).pull _

abbrev Qb (i : E) : Bund (latSpace p k n E) :=
  ⟨Q p k n i,(rankQ p k n i).isBundle⟩

variable (E)

abbrev tanBundle : QC (latSpace p k n E) :=
  qsum fun i : E => homObj (Qb p k n i) (Q p k n i)

abbrev drop (r : ℕ) : GD.Map (gd p k n E (r+1)) (gd p k n E r) (𝟙 _) :=
  lowerMap le_self_add


@[expose] def kernel (hr : 0 < r) :
    GD.LinearKernel p (drop p k n E r) (tanBundle p k n E) where
  read h i := tangent i h
  inj ha hb e := eq_of_tangent ha hb (congrFun e)
  surj v := by
    obtain ⟨a,h,e⟩ := exists_tangent hr v
    exact ⟨a,h,funext e⟩
  comp ha hb := funext fun i => tangent_follow i hr ha hb _ _
  map := by
    intro A B _ _ x a φ ha
    refine funext fun i => ?_
    change (homObj (Qb p k n i) (Q p k n i)).map φ rfl (tangent i ha) =
      tangent i (ha.map φ)
    refine ((Q p k n i).isBC φ (x := x) rfl).ext fun v => ?_
    exact (happ_map (E := Qb p k n i) φ rfl (tangent i ha) v).trans
      (tangent_map i φ ha (ha.map φ) rfl rfl v)

lemma effective (hr : 0 < r) : GD.Effective p (gd p k n E r) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl|h
    · rw [Nat.cast_succ,Nat.cast_zero,zero_add]
      exact effective_one p k n E
    rw [Nat.cast_succ]
    exact (kernel p k n E h).effective (lower_zarSurj _) (ih h)

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
