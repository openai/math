module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Quay

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.Ordnance
open Filter
variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ τ : Type} [Finite σ] [Finite τ]
    {b : A.ChartBook σ}
    {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}

lemma Freight.local_arr {X Y : A.Rig} {x : b.shelf.Active X} {y : b.shelf.Active Y}
    {i : Freighter (.refl ..) x y} (h : (localRoute b).ships i) :
    ∃ a : X.Arrow Y, a.transplant.fee = i.map.fee := by
  obtain ⟨p⟩ := h.pass True.intro
  have k : (b.booking Y).atRig Y LinearMap.id :=
    ⟨.refl _,by rw [Rig.Arrow.transplant_refl]; rfl⟩
  exact p k

lemma Edition.Into.widen_good [PlateauAPI R] (a : A.Armed) (s : A.Body)
    {D : A.Edition σ} {E : A.Edition τ} (w : D.Into E f) (v : D.Valid) :
    (Freight.widen D.chart E.chart f).Good where
  launch {X} x := (@eventually_ge_atTop A.Rig _ X).mono fun _ ⟨i⟩ y =>
    ⟨w.leg s v x y i,i,rfl⟩
  unique := by
    rintro _ _ _ _ _ _ ⟨i,e⟩ ⟨j,g⟩
    apply Quote.Leg.same
    rw [←e, ←g,a.policy.uniq i.move j.move]
  pre := by
    rintro _ _ _ _ _ _ _ _ h ⟨j,g⟩
    obtain ⟨i,e⟩ := Freight.local_arr h
    exact ⟨i.trans j, by
      erw [Rig.Arrow.transplant_trans]
      change j.transplant.fee.comp i.transplant.fee = _
      rw [e,g]; rfl⟩
  post := by
    rintro _ _ _ _ _ _ _ _ ⟨i,e⟩ h
    obtain ⟨j,g⟩ := Freight.local_arr h
    exact ⟨i.trans j, by
      erw [Rig.Arrow.transplant_trans]
      change j.transplant.fee.comp i.transplant.fee = _
      rw [e,g]; rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
