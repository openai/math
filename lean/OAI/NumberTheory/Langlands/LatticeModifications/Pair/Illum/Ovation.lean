module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Future
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Crossfade
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Chorus
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Trill
import OAI.NumberTheory.Langlands.MassBasic

/-! # Song and year seats -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}

open _root_.CategoryTheory Filter

variable {e : Spool f U} {g : Focus O} {a : O.Scope}
    (k : Mount e g) (r : Lens g) (u : a.Open)

abbrev idol := (k.setup r u).player

lemma anthem (sharp : g.Sharp) (s : f.Song I) :
    (idol k r u).play (e.chime s) = O.song s := by
  refine (k.setup r u).play _ _ fun i => ?_
  change _ ≫ₐ (r.read i).hom ≫ₐ _ = _
  erw [r.toll e sharp,← Mor.seq_assoc, toll (e.chime s) (r.wire i), Mor.seq_assoc]
  rfl

abbrev sunday (v : f.A U) (i : I) := (k.setup r u).player.act
  (Recast.row e.d (f.zone U) v i)

variable {z : O.ι → ℂ} (hz : z ∈ O.L.tube) (v : f.A U)

include hz in
lemma sits (m : O.future.MatchesNow (fun _ => O.venue.P.price z))
    (h : O.future.Bulk (fun _ => O.seed)) :
    O.future.Bulk (fun i => sunday k r u v i) := by
  let P := O.venue.P.price z
  let i := U.rankedDiagT f.H
  have fact (j : I) : P.Factor P (fun X => k.showpiece.action X (i (v.rep j)))
      (len _ (i (v.rep j))) :=
    k.billboard.choose_spec.revel.factor _ hz
  obtain ⟨⟨c,d,s⟩,_⟩ := m.bulk.mp h
  refine m.bulk.mpr ⟨⟨c,d,s.mono fun j j' => ⟨(fact j).high j'.1,(fact j).low j'.2⟩⟩,?_⟩
  obtain ⟨b,bv⟩ := (U.ranked (fun _ => f.H)).ok_rep v
  refine ⟨b * P.mass O.seed,bv.mono fun j hj =>
    ((fact j).mass O.seed).trans_le (mul_le_mul_of_nonneg_right (le_trans ?_ hj) (P.mass_nonneg _))⟩
  exact le_of_eq (((U.rankedDiag_scales f.H).len_mul (v.rep j)).trans (one_mul _))

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
