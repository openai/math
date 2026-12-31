module

public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Receipt
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg.Insertion
import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready.SaleLeg
import OAI.NumberTheory.Langlands.LatticeModifications.At

/-!
# Vend receipts
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Lab

namespace Till

variable [Price.InitialAPI] [BookLaw] [SealLaw]
    {σ : Type} {L : Lab σ} {d : Direction L} {A : Scene L}
    {T : Till d} {G : Graph} {x : G.Rep T.home.C.Obj}
    {i : A.seed.Map G} {m : Seal.Mode} {ℓ : ℕ}

theorem receipt
    (a : A.Ready)
    (v : (⟨T,x.pre i⟩ : A.Passbook d).Valid m ℓ)
    (sold : A.SoldAt m T.home d.old (x.pre i) 1)
    (r : (T.room x).Ready)
    (showcase : ∀ n, T.Showcase ((T.room x).sec n) ((T.room x).see n)) :
    T.Receipt x i m := by
  let S := T.room x
  have := v.finite
  have w : T.home.License L d.old := v.license
  have u (n) := (showcase n).staffed.license w.safe
  have iso (n) : Nonempty ((((S.gen n).pre i).post (S.see n).h) ≅ x.pre i) :=
    ⟨Graph.Rep.isoPre (r.comp_see n).some i⟩
  refine ⟨r,showcase,fun n => ?_,fun {_} => VenueHelp.ships (u _),?_⟩
  · apply (a.soldAt_leg (u n) w ((showcase n).leg.restrict w.safe)).mpr
    simpa only [mul_one] using sold.of_iso (iso n).some.symm
  · intro n f Y X t rep
    obtain ⟨g,t',s⟩ := (showcase n).leg.insert (u n) w t rep
    exact ⟨g,t'.of_iso (Graph.Rep.isoPost (iso n).some _),s⟩

end Till
end OAI.NumberTheory.Langlands.LatticeModifications
