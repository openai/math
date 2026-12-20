module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Routes

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {r : Row} {v : Spot K r}

section
variable {w : Spot L r} (f : K →+* L) (h : w.under f = v)

private def mapAlg : v.F →ₐ[Ground r] w.F :=
  { map f h with commutes' := map_algebraMap f h }

lemma map_surj_deg (e : v.deg = w.deg) : Function.Surjective (map f h) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mapAlg f h).toLinearMap) (by rw [v.finrank, w.finrank, e])).mp (map f h).injective

lemma mapG_surj_deg (e : v.deg = w.deg) : Function.Surjective (mapG f h) := by
  let g := RingEquiv.ofBijective (map f h) ⟨(map f h).injective, map_surj_deg _ _ e⟩
  intro x
  refine ⟨GL2.map g.symm.toRingHom x, ?_⟩
  ext <;> exact g.apply_symm_apply _

include h in
lemma deg_le_map : v.deg ≤ w.deg := by
  rw [← v.finrank, ← w.finrank]
  exact (mapAlg f h).toLinearMap.finrank_le_finrank_of_injective (map f h).injective

lemma mapG_post_unique (only : ∀ u : Spot L r, u.under f = v → u = w) (x : GL2 v.F) :
    Ade.mapG f (v.place.postG x) = w.place.postG (mapG f h x) := by
  rw [Place.postG_def, Place.postG_def, Ade.mapG_postG]
  refine congrArg (Ade.postG r) (show B.mapG r f (v.postG x) = w.postG (mapG f h x) from
    B.ext_readG fun u => ?_)
  by_cases e : u = w
  · subst u; rw [← mapG_readG f h, readG_postG, readG_postG]
  · rw [← mapG_readG f (w := u) rfl, readG_postG_of_ne (mt (only u) e),
      map_one, readG_postG_of_ne e]

end
variable {w : Spot K r} (f : K →+* K) (h : w.under f = v)

lemma under_inj_endo : Function.Injective (under (r := r) f) :=
  Finite.injective_iff_surjective.mpr (under_surjective f)

include h in
lemma deg_endo : v.deg = w.deg := by
  let σ := Equiv.ofBijective (under (r := r) f) ⟨under_inj_endo f, under_surjective f⟩
  have le (u) : (σ u).deg ≤ u.deg := deg_le_map f rfl
  have e := Equiv.sum_comp σ deg
  rw [← h]
  exact (Finset.sum_eq_sum_iff_of_le (fun u _ => le u)).mp e w (Finset.mem_univ _)

lemma mapG_post_endo (x : GL2 v.F) :
    Ade.mapG f (v.place.postG x) = w.place.postG (mapG f h x) :=
  mapG_post_unique f h (fun _ hu => under_inj_endo f (hu.trans h.symm)) x

end Spot

end OAI.NumberTheory.RankCircuits.LT
