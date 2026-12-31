module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.ReloadAPI
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.Stock.Step.StepInert
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.BUP.UltraHom

/-! # Kernel distances under reload -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open Reel Recast

section
variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
variable {K : BUP U C} (dub : Dub K) (X : Film K)

/-- An actual arrow representative (cospan fraction; allow replacing the target). -/
structure Rowing {Z} (f : Mor X.get Z) where
  target : Film K
  iso : IsoA Z target.get
  rows (i) : Mor (X.rep i) (target.rep i)
  square : f ≫ₐ iso.hom = dub.map _ _ rows

lemma rowed (v : K.Valid) {Z} (f : Mor X.get Z) : Nonempty (Rowing dub X f) := by
  obtain ⟨y,⟨e⟩⟩ := v.exists_rep Z
  obtain ⟨z,a,b,d,q⟩ := v.verdier.cospan (X := X.pre) (Y := y) (f ≫ e.inv)
  let Y : Film K := ⟨z.1,z.2⟩
  let u := e.symm.trans (asIso (K.q.h.map a))
  let h : ∀ i, Mor (X.rep i) (Y.rep i) := fun i => (K.eval i).h.map b
  refine ⟨Y, ⟨u.hom,u.inv,u.hom_inv_id,u.inv_hom_id⟩,h, ?_⟩
  obtain ⟨p,b',r⟩ := dub.raw _ _ h
  have pb : p = b := K.pre_hom_ext fun i => r i
  rw [b', pb]
  erw [Category.assoc] at q
  exact q

end

open Emission Supply PIT

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m} {g : Focus O} {e : Spool f U}
variable {a : O.Scope}
variable {d : O.Acc} {k : Mount e g} {r : Lens g} {u : a.Open}
namespace Reload
open Reel Recast
variable (s : Reload d k r u)

open Pair.Flash Filter
open scoped Topology
variable {v : f.A U} {Z : O.C.ac} (p : Mor (k.patrons v) Z)
abbrev Row := Rowing s.reel.dub (s.reel.useRow v)
  ((s.rise v).inv ≫ₐ s.reel.acc.map p)

lemma row [BUP.Law] [U.CI] {z} (hz : z ∈ O.L.tube) :
    Nonempty (s.Row p) :=
  rowed _ _ (s.displays z hz).fits.valid _

variable {s p} (x : s.Row p)
variable {L : Eyeline (k.setup r u).player} (t : Pair.Flash s.reel e.cast L)
variable (h : Pair.Flash.Script L)

/-- θ◇b followed by viewer of the row-arrow. -/
abbrev dot (i) :=
  e.toEcho.A.wr (h i) (diagonal U (v.rep i)) ≫ₐ
    (lamp (a := L) _).hom ≫ₐ L.view.map (x.rows i)

abbrev item (L : Eyeline (k.setup r u).player) (p : Mor (k.patrons v) Z) :=
  (lamp (a := L) v).hom ≫ₐ L.view.map p

local notation "P" => plan U (Echo.coeff U f.W)
variable (up : t.Upright) (dir : t.Directs h)
include up dir

lemma rowed_arrow :
    e.cast.loc.map (item L p) ≫ₐ (t.roll x.iso).hom =
      (P).map (e.cast.lift (L.wire ⊗ₒ v)) (t.via.raw x.target.pre)
        (dot x h) := by
  have a : s.reel.acc.map p ≫ₐ x.iso.hom = (s.rise v).hom ≫ₐ s.reel.dub.map _ _ x.rows := by
    rw [← x.square,Mor.seq_assoc,IsoA.hom_inv_seq]
    rfl
  erw [item,AF.map_seq,Mor.seq_assoc,t.roll_nat _ _ p _ a,← Mor.seq_assoc]
  change (t.scene (s.rise v)).hom ≫ₐ _ = _
  rw [s.shows t h up dir v]
  change (aid _ ≫ₐ (P).map _ _ _) ≫ₐ _ = _
  erw [Mor.aid_seq,← ULPlan.map_seq]
  exact (P).map_congr _ _ fun _ => Mor.seq_assoc ..

lemma pull :
    e.cast.loc.sub (item L p).ker =
      (P).sub (e.cast.lift (L.wire ⊗ₒ v)) (fun i => (dot x h i).ker) := by
  refine Eq.trans ?_ ((P).sub_ker (e.cast.lift (L.wire ⊗ₒ v)) (t.via.raw x.target.pre) (dot x h)).symm
  erw [s.ready.legal.scale.exact.sub_ker,← rowed_arrow x t h up dir]
  exact ((t.roll x.iso).hom_monic.ker_seq _).symm

lemma distance (b : ∀ i, Sb ((e.toEcho.F (L.wire ⊗ₒ v)).rep i)) :
    Tendsto (fun i => (len _).sbDist ((U.rankedDiag f.W.C).sub (b i)) (dot x h i).ker) U.f
      (𝓝 ((len _).sbDist ((plan U f.W.C).sub (e.toEcho.F (L.wire ⊗ₒ v)) b) (item L p).ker)) := by
  have z := (plan U f.W.C).sendFamily_sub _ _ _
    (U.pass_ranked _ (fun _ => U.rankedDiag_scales f.W.C)) _ b
  erw [← s.ready.legal.scale.sbDist_eq,z,pull x t h up dir]
  exact (U.ranked_transfers (fun _ => Echo.coeff U f.W)).sbDist (e.cast.lift (L.wire ⊗ₒ v))
    (fun i => (U.rankedDiag f.W.C).sub (b i)) (fun i => (dot x h i).ker)

lemma explicit (b : ∀ i, Sb ((L.wire ⊗ₒ v).rep i)) :
    Tendsto (fun i => (len _).sbDist
      (e.toEcho.F.sub ((U.rankedDiag f.H).sub (b i))) (dot x h i).ker) U.f
      (𝓝 ((len _).sbDist (e.toEcho.F.sub ((plan U f.H).sub (L.wire ⊗ₒ v) b)) (item L p).ker)) := by
  erw [e.step.sub (L.wire ⊗ₒ v) b]
  have z i : e.toEcho.F.sub ((U.rankedDiag f.H).sub (b i)) =
      (U.rankedDiag f.W.C).sub (f.W.F.sub (b i)) := by
    erw [U.rankedDiag_sub, U.rankedDiag_sub]
    exact e.step.sub _ _
  simp only [z]
  exact distance x t h up dir (fun i => f.W.F.sub (b i))

end Reload

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
