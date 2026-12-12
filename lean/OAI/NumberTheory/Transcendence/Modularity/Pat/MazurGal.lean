module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.MazurPar
public import OAI.NumberTheory.Transcendence.Modularity.Pat.MazurObstruction
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CGalPat

/-!
# Galois action after coefficient changes
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Pat Pat.MZ Arith
open Nat (Primes)
open scoped CScalar

namespace LLC.GalPat

variable {p : Primes} (P : GalPat p)

def residueActions : Actions p :=
  fun m => Par.actBC (kBar p) (K_co m).isOpen (P.mod m)

lemma residue_pull : Pull P.residueActions :=
  fun hg a x =>
    Par.actBC_pull _ _ _ _ _ _ hg.2 a (P.mod_pull hg a) x

lemma residue_apply (m a x) :
    P.residueActions m a (Par.map (algebraMap _ _) x) = Par.map (algebraMap _ _) (P.mod m a x) :=
  Par.actBC_apply ..

def residueExtension (q : Primes) :
    MazurAmbient.Extension (mazurPar _ P.mod q) (mazurPar _ P.residueActions q) where
  f _ := Par.map (algebraMap _ _)
  pull h x := (Par.map_pull _ h.2 _ x).symm
  gal m _ x := P.residue_apply m _ x
  span m := (Par.isBC (K_co m).isOpen).span_range
  detect _ _ _ hc := Par.detect hc

lemma exists_geom (h : HasMazur p P.mod) {q} (hne : q ≠ p) :
    Nonempty (Geom P.residueActions q) :=
  (h q hne).map (fun M => M.extend (P.residueExtension q))

def integrals (m : Lvl) : Representation (OBar p) GQ (Par (K m) (OBar p)) :=
  Par.actBC _ (K_co m).isOpen (P.adic m)

lemma to_complex (m a x) :
    P.cx m a (Par.map (oToC p) x) =
      Par.map (oToC p) (P.integrals m a x) :=
  Par.actBC_map _ (K_co m).isOpen (P.adic m) (oToC p) (fun y => P.cx_map m a y) x

lemma to_residue (m a x) :
    P.residueActions m a (Par.map (IsLocalRing.residue _) x) =
      Par.map (IsLocalRing.residue _) (P.integrals m a x) := by
  refine Par.actBC_map _ (K_co m).isOpen (P.adic m) _ (fun y => ?_) x
  have h (y : Par (K m) ℤ_[p]) : Par.map (IsLocalRing.residue (OBar p))
      (Par.map (algebraMap _ _) y) =
      Par.map (algebraMap _ (kBar p)) (Par.map PadicInt.toZMod y) :=
    Subtype.ext (funext fun _ => residue_algebraMap_zp p (Local.Qpbar p) _)
  rw [h, h, P.residue_apply, P.mod_map]


end LLC.GalPat
end OAI.NumberTheory.Transcendence.Modularity
