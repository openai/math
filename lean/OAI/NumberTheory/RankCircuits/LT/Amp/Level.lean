module

public import OAI.NumberTheory.RankCircuits.LT.Amp.GL
public import OAI.NumberTheory.RankCircuits.LT.Amp.Texture
public import OAI.NumberTheory.RankCircuits.LT.Amp.Ledger

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Ade

open Filter Topology
open XL.Auto GL2

open Amp
variable {K : Type} [Field K] [NumberField K]

variable {D : Amp (GL2 (Ade K))}

lemma level_conj {P} (l : level K P) {s} (hs : IsCompact s) :
    level K (fun g => ∀ x ∈ s, P (x⁻¹*g*x)) := by
  rw [level_iff] at *
  have w : ∀ᶠ p in 𝓝ˢ s ×ˢ 𝓝 1,
      getG none p.2 = 1 → P (p.1⁻¹*p.2*p.1) := by
    refine hs.mem_nhdsSet_prod_of_forall (fun x _ => ?_)
    have t := (show Continuous (fun p : GL2 (Ade K) × _ => p.1⁻¹*p.2*p.1) by fun_prop).tendsto (x,1)
    simp only [mul_one, inv_mul_cancel, nhds_prod_eq] at t
    exact (t.eventually l).mono fun p h e => h (by simp [e])
  obtain ⟨_,u,_,v,w⟩ := mem_prod_iff.mp w
  exact mem_of_superset v fun g hg e x hx => w (a := (x,g)) ⟨subset_of_mem_nhdsSet u hx,hg⟩ e

lemma leftLevel.mul_left (d : leftLevel K D) (A) : leftLevel K (A * D) := by
  obtain ⟨s,c,w⟩ := A.exists_within
  refine level_mono (level_conj d c) (fun g e => ?_)
  have eqn (x) (hx : x ∈ s) : point (g*x) * D = point x * D := by
    rw [show g*x = x*(x⁻¹*g*x) by simp [← mul_assoc], point_mul, mul_assoc, e x hx]
  ext f hf
  rw [point_mul_apply _ _ hf,Amp.mul_apply A D (by fun_prop),Amp.mul_apply A D hf]
  simp only [← mul_assoc]
  exact w (by fun_prop) (by fun_prop) fun x hx => by
    rw [← point_mul_apply _ _ hf, eqn x hx, point_mul_apply _ _ hf]

lemma rightLevel.mul_right (d : rightLevel K D) (A) : rightLevel K (D * A) := by
  simpa using (d.star.mul_left (Star.star A)).star

/-- Texture supported at the archimedean factors. -/
def ArchTexture (D : Amp (GL2 (Ade K))) : Prop :=
  (placeG K).Texture (Set.range (Spot.place (K := K) (r := none))) D

lemma ArchTexture.smooth (h : ArchTexture D)
    {A : Amp (GL2 (Ade K))} (l : leftLevel K (D*A)) : (D*A).Smooth := by
  unfold ArchTexture at h
  refine h.smooth_of_left ((level_iff.mp l).mono (fun g hg h => hg ?_))
  refine B.ext_readG fun v => ?_
  rw [map_one]
  exact h v.place (not_not.mpr (Set.mem_range_self v))

lemma archTexture_prod
    (U : ∀ v : Spot K none, Amp (GL2 v.F)) (h : ∀ v, (U v).Smooth)
    (c : ((Finset.univ : Finset (Spot K none)) : Set (Spot K none)).Pairwise
      (Function.onFun Commute (fun v => (U v).push v.place.postG))) :
    ArchTexture (Finset.univ.noncommProd (fun v => (U v).push v.place.postG) c) := by
  unfold ArchTexture
  rw [← Set.image_univ, ← Finset.coe_univ]
  exact Bank.texture_noncommProd _ _ (by intro v w e; simpa using e) _
    (fun v _ => (placeG K).texture_singleton v.place (h v)) c

lemma smooth_postG_mul {U : Amp (GL2 (B K none))} (h : U.Smooth)
    (l : leftLevel K (U.push (postG none)*D)) : (U.push (postG none)*D).Smooth :=
  ((rowG K).texture_singleton none h).smooth_of_left
    ((level_iff.mp l).mono fun _ hg z => hg (z none (by simp)))

end OAI.NumberTheory.RankCircuits.LT.Ade
