module

public import OAI.NumberTheory.Langlands.LatticeModifications.FrameLift

/-! # Ghost transitivity for frames -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {l : ℕ∞} {E : Type}
variable {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]
variable {L M : Lat p n R}

omit [ZeroCast R p] [PerfectRing R p] in
/-- Equivalences of lattices extend to ghost changes. -/
lemma Lat.existsUnique_aut (d : L.sub ≃ₗ[WittVector p R] M.sub) :
    ∃! a : Aut p n R, ∀ x, a x.val = (d x).val := by
  have bc := M.isBC.comp (IsBC.equiv d)
  refine ⟨L.isBC.compare bc, L.isBC.compare_apply bc, fun a h ↦ ?_⟩
  apply LinearEquiv.toLinearMap_injective
  exact L.isBC.ext fun x ↦ (h x).trans (L.isBC.compare_apply bc x).symm

lemma Lat.transport_eq (d : L.sub ≃ₗ[WittVector p R] M.sub) (a : Aut p n R)
    (h : ∀ x, a x.val = (d x).val) :
    L.transport a = M := by
  refine Lat.ext (Submodule.ext fun v ↦ ?_)
  rw [mem_transport]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (h ⟨x,hx⟩).symm ▸ (d ⟨x,hx⟩).property
  · intro hv
    obtain ⟨x,hx⟩ := d.surjective ⟨v,hv⟩
    exact ⟨_,x.property, (h x).trans (congrArg Subtype.val hx)⟩

namespace LatFr

lemma exists_gauge (hl : 0 < l) (x y : LatFr p n l R) :
    ∃ g, x.gauge g = y := by
  obtain ⟨d,hd⟩ := Lat.exists_equiv_jet hl ((x.jetEquiv rfl).trans (y.jetEquiv rfl).symm)
  obtain ⟨a,h⟩ := (Lat.existsUnique_aut d).exists
  obtain ⟨g,rfl⟩ := MatUnit.aut.surjective a
  refine ⟨g, transport_eq _ _ _ (Lat.transport_eq d _ h) (fun v hv ↦ ?_)⟩
  rw [show (⟨_,hv⟩ : y.lat.sub) = d v from Subtype.ext (h v),
    ← jetEquiv_jet', hd, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    jetEquiv_jet']

omit [PerfectRing R p] in
lemma coord_injective (x : LatFr p n ⊤ R) : Function.Injective x.coord := by
  obtain ⟨L,h⟩ : ∃ L, x.lat = L := ⟨_,rfl⟩
  obtain ⟨d,rfl⟩ := x.exists_ofCoord (by simp) h
  exact fun _ _ e ↦ d.injective (funext fun i ↦ JetRing.topEquiv.injective (congrFun e i))

lemma gauge_injective (x : LatFr p n ⊤ R) : Function.Injective (fun g ↦ x.gauge g) := by
  have aux (y z : LatFr p n ⊤ R) (h : y = z) (a : y.lat.sub) (b : z.lat.sub)
      (e : y.coord a = z.coord b) : a.val = b.val := by
    subst z
    exact congrArg Subtype.val (y.coord_injective e)
  intro g g' h
  apply MatUnit.aut.injective
  apply LinearEquiv.toLinearMap_injective
  exact x.lat.isBC.ext fun v ↦ aux _ _ h (x.lat.transportEquiv _ v)
    (x.lat.transportEquiv _ v)
    ((transport_coord _ x v).trans (transport_coord _ x v).symm)

end LatFr

lemma Frames.exists_gauge (hl : 0 < l) (x y : Frames p n E l R) :
    ∃ g, x.gauge g = y := by
  choose g hg using fun i ↦ LatFr.exists_gauge hl (x i) (y i)
  exact ⟨g,funext hg⟩

lemma Frames.gauge_bijective (x : Frames p n E ⊤ R) :
    Function.Bijective (fun g ↦ x.gauge g) :=
  ⟨fun _ _ h ↦ funext fun i ↦ (x i).gauge_injective (congrFun h i),
    fun y ↦ Frames.exists_gauge (by simp) x y⟩

end OAI.NumberTheory.Langlands.LatticeModifications
