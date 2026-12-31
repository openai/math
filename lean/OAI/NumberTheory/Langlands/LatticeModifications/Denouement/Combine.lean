module

public import OAI.NumberTheory.Langlands.LatticeModifications.PerformanceCurtain
public import OAI.NumberTheory.Langlands.Calibration.SwayAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet

/-!
# Calibrating a script using two local bills
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Denouement


open DG Calibration Lab _root_.CategoryTheory

variable {ι : Type} {L : Lab ι} {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {V : L.Venue} {t : Performance V.C N}

variable [LocalAPI N]
    (w : V.Staffed) (r : V.Festive t)
    (complete : ∀ z ∈ L.tube, (V.P.price z).Complete) {g : V.C.Obj → ℂ}
include w r complete

/-- One interior point suffices for the entire tube. -/
lemma enter {z} (hz : z ∈ L.tube) (h : Admits t.action (V.P.price z) g) :
    g ∈ V.curtain t := by
  obtain ⟨i,_,bench⟩ := w
  intro y hy
  have conn := L.convex_tube.isPreconnected.image _ bench.cont
  have p := (r.lit hz).continueOn r.regular conn ⟨_,hz,rfl⟩ ⟨_,hy,rfl⟩
    (by rintro _ ⟨_,hx,rfl⟩; exact complete _ hx)
    (by rintro _ ⟨_,hx,rfl⟩; exact Or.inl (r.lit hx))
  rwa [Admits,← p.2]

lemma combine [CurtainLaw N] [SwayAPI N]
    {z} (hz : z ∈ L.tube)
    {U R : ℕ → V.C.triCat → Prop} {k n : ℕ}
    (sways : Sways t.action (V.P.price z) U R k)
    (size : 2 * (k+1) ≤ n)
    (cover : IsCover (V.P.price z) U R n)
    (c : IsCharge (C := V.C.triCat) g)
    (left : ∃ l : Venue.Writer ι, ∀ m, 0 < m → ∀ X, U m X → g X = l (V.P.χ X))
    (right : ∃ l : Venue.Writer ι, ∀ m, 0 < m → ∀ X, R m X → g X = l (V.P.χ X)) :
    g ∈ V.curtain t := by
  obtain ⟨l,u⟩ := left
  obtain ⟨f,v⟩ := right
  have h := CurtainLaw.writer w r l z hz
  have i := CurtainLaw.writer w r f z hz
  refine enter w r complete hz ?_
  have glue (π : ℂ →+ ℝ)
      (a : (fun X => π (l (V.P.χ X))) ∈ dir t.action (V.P.price z))
      (b : (fun X => π (f (V.P.χ X))) ∈ dir t.action (V.P.price z)) :
      (fun X => π (g X)) ∈ dir t.action (V.P.price z) := by
    apply SwayAPI.glue r.regular (r.lit hz) (complete z hz) sways size cover a b
    · exact ⟨fun X x y => congrArg π ((u n (by omega) X x).symm.trans (v n (by omega) X y)),
        fun X x => congrArg π (u 1 Nat.one_pos _ x),
        fun X y => congrArg π (v 1 Nat.one_pos _ y)⟩
    · exact fun _ _ _ e => (congrArg π (c e)).trans (map_add _ _ _)
  exact ⟨glue Complex.reAddGroupHom h.1 i.1, glue Complex.imAddGroupHom h.2 i.2⟩


end OAI.NumberTheory.Langlands.LatticeModifications.Denouement
