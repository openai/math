module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Starlight.Latitude
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Camera

/-! Peeling in the active pocket -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open Pocket

section
variable {S E : Ac.{0}} [Tensor S] {F : AF S E} {A : Active F}
variable {T : Store.{0}} {d : Stored T A} {r : T.Region}
variable {D : S} (u : IsoA (passive d r (tUnit _)) (passive d r D))

def append (X : S) : IsoA (passive d r X) (passive d r (X ⊗ₒ D)) :=
  let v : IsoA (F (tUnit _)) (F D) := (forget d r).iso u
  package (A.addIso v X) ((show d.Supports r v.hom from u.hom.2).addIso X)

lemma append_natural {X Y} (g : Mor X Y) :
    (passive d r).map g ≫ₐ (append u Y).hom =
      (append u X).hom ≫ₐ (passive d r).map (g ▷ₐ D) := by
  let v : IsoA (F (tUnit _)) (F D) := (forget d r).iso u
  refine Subtype.ext (show F.map g ≫ₐ (A.addIso v Y).hom =
    (A.addIso v X).hom ≫ₐ F.map _ from ?_)
  rw [← A.openR_passive v, Active.openR,IsoA.hom_inv_seq]
end

namespace Starlight.Substitution

variable {I J : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} {b : J → f.A U} (s : f.Substitution U b)

def twist {j k} (g : Mor (b j) (b k)) :
    Mor (f.via U (s.t j)) (f.via U (s.t k)) :=
  (s.rewire j).inv ≫ₐ (g ▷ₐ _) ≫ₐ (s.rewire k).hom

variable (e : Spool f U)
local notation "P" => passive e.toEcho.d (f.zone U)

abbrev Plug := IsoA (P (tUnit _)) (P (f.via U s.d))

variable (u : s.Plug e)

def turn (j) : IsoA (P (b j)) (P (f.via U (s.t j))) :=
  (append u _).trans ((P).iso (s.rewire j))


abbrev pulse (j) : Mor (e.toEcho.F (b j)) (e.toEcho.F (f.via U (s.t j))) :=
  (s.turn e u j).hom.1

lemma natural {j k} (g : Mor (b j) (b k)) :
    (P).map g ≫ₐ (s.turn e u k).hom =
      (s.turn e u j).hom ≫ₐ (P).map (s.twist g) := by
  simp only [turn, IsoA.trans_hom, AF.iso_hom]
  rw [← Mor.seq_assoc, append_natural, Mor.seq_assoc, Mor.seq_assoc,
    ← AF.map_seq,← AF.map_seq, twist,IsoA.hom_inv_seq]

/-- Explicit battery charges in the seed region. -/
structure Supply where
  charge (i) : IsoA (f.W.F (tUnit _)) (f.W.F ((f.via U s.d).rep i))
  supports (i) : f.W.stored.Supports f.regionSeed (charge i).hom

include e in
lemma reserve (r : I → f.T.Region) (bank : ∀ i, f.T.Bank (r i))
    (sub : ∀ i, r i ≤ f.regionSeed) :
    ∃ a : s.Supply, ∀ i, f.W.stored.Supports (r i) (a.charge i).hom := by
  let cap i :=
    (shapely _ (bank i) (e.toEcho.shapely)
      (d := f.W.stored) (tUnit _) _ ((len_tUnit _).trans (s.one i).symm)).some
  let z i := (forget _ _).iso (cap i)
  have h (i) : f.W.stored.Supports (r i) (z i).hom := (cap i).hom.2
  exact ⟨⟨z,fun i => (h i).mono (sub i)⟩,h⟩

include e in
lemma supply : Nonempty s.Supply := by
  obtain ⟨i,r⟩ := ((U.store_bank _ _).mp e.shared.bank).exists
  exact ⟨(s.reserve e (fun _ => f.regionSeed) (fun _ => r) (fun _ => le_rfl)).choose⟩

namespace Supply
variable {s} (a : s.Supply)

def plug : s.Plug e :=
  package ((U.ranked (fun _ => f.W.C)).iso _ _ a.charge)
    (e.step.supports_map _ _ _ _ (.of_forall a.supports))

def turn (j i) :
    IsoA (f.W.F ((b j).rep i)) (f.W.F ((f.via U (s.t j)).rep i)) :=
  (f.W.A.addIso (a.charge i) _).trans (f.W.F.iso (s.raw j i))

lemma turn_eq (j) :
    (s.pulse e (a.plug e) j) =
      e.toEcho.cue _ _ (fun i => (a.turn j i).hom) := by
  change (e.toEcho.F.map (tRUnit (b j)).inv ≫ₐ
      e.toEcho.A.wl (b j) (e.toEcho.cue (tUnit _) (f.via U s.d) (fun i => (a.charge i).hom))) ≫ₐ
      e.toEcho.F.map ((U.ranked _).map (b j ⊗ₒ _) _ (fun i => (s.raw j i).hom)) = _
  have h : (tRUnit (b j)).inv =
      (U.ranked _).map (b j) _ (fun i => (tRUnit ((b j).rep i)).inv) := rfl
  rw [h,e.toEcho.map,e.toEcho.wl,e.toEcho.map,e.toEcho.seq,e.toEcho.seq]
  rfl

lemma line_eq (j) (x : f.A U) :
    e.toEcho.A.wl x (s.pulse e (a.plug e) j) =
      e.toEcho.cue _ _ (fun i => f.W.A.wl (x.rep i) (a.turn j i).hom) := by
  rw [turn_eq,e.toEcho.wl]

end Supply

end Starlight.Substitution

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
