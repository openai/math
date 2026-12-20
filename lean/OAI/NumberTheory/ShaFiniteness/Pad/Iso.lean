module

public import OAI.NumberTheory.ShaFiniteness.Adelic.CRT
public import OAI.NumberTheory.ShaFiniteness.Green.Base
public import OAI.NumberTheory.RankCircuits.EC.Disk
import OAI.NumberTheory.ShaFiniteness.Green.Local
import OAI.NumberTheory.ShaFiniteness.Pad.Transport

/-!
# Isometries of absolute worlds
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.ShaFiniteness

variable {p : Nat.Primes}

/-- Transport the absolute value. -/
def PadIso (e d : Pad p) (g : AutC) : Prop :=
  ∀ z, ‖d (g z)‖ = ‖e z‖

variable {e d : Pad p} {g : AutC} {K : Amb}

lemma PadIso.inv (h : PadIso e d g) : PadIso d e g⁻¹ :=
  fun z => by simpa using (h (g⁻¹ z)).symm

lemma PadIso.padMap (h : PadIso e d g) (x) : g (padMap e x) = padMap d x := by
  rw [← padMap_eq (e := g.trans d) h]
  exact g.apply_symm_apply _

lemma PadIso.map_padQ (h : PadIso e d g) :
    (padQ e).map g.toRingHom.toRatAlgHom = padQ d := by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,(h.padMap x).symm⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨_, padMap_mem e x, h.padMap x⟩

lemma Fixes.map_eq (hg : Fixes g K) :
    K.map g.toRingHom.toRatAlgHom = K := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    change g x ∈ K
    rwa [hg x hx]
  · exact fun x hx => ⟨x,hx,hg x hx⟩

lemma PadIso.map_local (h : PadIso e d g) (hg : Fixes g K) :
    (K ⊔ padQ e).map g.toRingHom.toRatAlgHom = K ⊔ padQ d := by
  rw [IntermediateField.map_sup, h.map_padQ, hg.map_eq]

lemma PadIso.green (h : PadIso e d g) (E : Geo) (P : Pt) :
    green E (.fin d) (E.auto g P) = green E (.fin e) P :=
  green_transport (K := ⊤) (fun _ _ => h _) (mem_defined.mpr ⟨trivial,trivial⟩)

lemma PadIso.rho (h : PadIso e d g) (E : Geo) (P : Pt) :
    E.rho (.fin d) (E.auto g P) = E.rho (.fin e) P :=
  rho_fin_transport _ _ (h _)

lemma toRep (K : Amb) [NumberField K] (e : Pad p) :
    ∃ d : Pad p, IsRep K d ∧ ∃ g : AutC, Fixes g K ∧ PadIso e d g := by
  obtain ⟨d,hd,h⟩ := exists_rep K e
  exact ⟨d,hd,Pad.absTransport K e d h⟩

end OAI.NumberTheory.ShaFiniteness
