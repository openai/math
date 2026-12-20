module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Reach
public import OAI.NumberTheory.RankCircuits.LT.Finite.Hinge

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {p : Nat.Primes} {v : Spot K (some p)}

section
variable {w : Spot L (some p)} (f : K →+* L) (h : w.under f = v) (e : v.deg = w.deg)

lemma map_pi : mapU f h v.pi = w.pi := by ext; simp

section
variable (ρ : GL2 (Ade K) →* GL2 (Ade L)) (c : Continuous ρ)
    (k : ∀ x, ρ (v.place.postG x) = w.place.postG (mapG f h x))

include k in
private lemma diag_nat : ρ (diagA v.P) = diagA w.P := by
  rw [P, ← Place.postG_diagA, k, map_diagA]
  change w.place.postG (diagA (mapU f h _)) = _
  rw [map_pi, Place.postG_diagA, P]

include c k e

private lemma sub_nat {S : Subgroup (GL2 v.F)} {J : Subgroup (GL2 w.F)}
    (compact : IsCompact (S : Set (GL2 v.F)))
    (j : ∀ x, mapG f h x ∈ J ↔ x ∈ S) :
    ((Amp.sub S).push v.place.postG).push ρ =
      (Amp.sub J).push w.place.postG := by
  have eq : S.map (mapG f h) = J := by
    ext y
    exact ⟨by rintro ⟨x,hx,rfl⟩; exact (j x).mpr hx,
      by obtain ⟨x,rfl⟩ := mapG_surj_deg f h e y; exact fun hy => ⟨x, (j x).mp hy, rfl⟩⟩
  rw [← eq, ← sub_push_map compact (continuous_mapG ..),
    push_push _ v.place.continuous_postG c,
    push_push _ (continuous_mapG ..) w.place.continuous_postG]
  simp only [k]

lemma eK_nat : v.eK.push ρ = w.eK :=
  sub_nat f h e ρ c k v.ballG_compact (fun _ => mapG_ballG ..)

lemma T_nat : v.T.push ρ = w.T := by
  have a : v.rootQ = w.rootQ := by simp [rootQ, size, e]
  rw [T, push_smul, push_mul _ _ c, push_mul _ _ c, push_point c,
    eK_nat f h e ρ c k, diag_nat f h ρ k, a, T]

lemma eI_nat : v.eI.push ρ = w.eI :=
  sub_nat f h e ρ c k v.iw_compact (fun x => by rw [mem_iw, mem_iw, mapG_ballG]; simp)

lemma U_nat : v.U.push ρ = w.U := by
  have a : v.rootQ = w.rootQ := by simp [rootQ, size, e]
  rw [U, push_smul, push_mul _ _ c, push_mul _ _ c, push_point c,
    eI_nat f h e ρ c k, diag_nat f h ρ k, a, U]

end

include e

lemma eK_split_push :
    v.eK.push (fun x => w.place.postG (mapG f h (v.place.readG x))) = w.eK :=
  eK_nat f h e (w.place.postG.comp ((mapG f h).comp v.place.readG))
    (w.place.continuous_postG.comp ((continuous_mapG ..).comp v.place.continuous_readG))
    (fun x => congrArg w.place.postG (congrArg (mapG f h) (v.place.readG_postG x)))

lemma T_split_push :
    v.T.push (fun x => w.place.postG (mapG f h (v.place.readG x))) = w.T :=
  T_nat f h e (w.place.postG.comp ((mapG f h).comp v.place.readG))
    (w.place.continuous_postG.comp ((continuous_mapG ..).comp v.place.continuous_readG))
    (fun x => congrArg w.place.postG (congrArg (mapG f h) (v.place.readG_postG x)))

end

variable {w : Spot K (some p)} (f : K →+* K) (h : w.under f = v)
include h

lemma eK_auto : v.eK.push (Ade.mapG f) = w.eK :=
  eK_nat f h (deg_endo f h) _ (Ade.continuous_mapG f) (mapG_post_endo f h)

lemma T_auto : v.T.push (Ade.mapG f) = w.T :=
  T_nat f h (deg_endo f h) _ (Ade.continuous_mapG f) (mapG_post_endo f h)

lemma eI_auto : v.eI.push (Ade.mapG f) = w.eI :=
  eI_nat f h (deg_endo f h) _ (Ade.continuous_mapG f) (mapG_post_endo f h)

lemma U_auto : v.U.push (Ade.mapG f) = w.U :=
  U_nat f h (deg_endo f h) _ (Ade.continuous_mapG f) (mapG_post_endo f h)

end Spot

end OAI.NumberTheory.RankCircuits.LT
