module
public import OAI.NumberTheory.RankCircuits.EC.Depth
public import OAI.NumberTheory.RankCircuits.EC.Guard
public import OAI.NumberTheory.RankCircuits.EC.SmallSeed

/-!
# Tempering a finite set of seed labels

All bad primes and infinity are fixed **rational** places,
and seed depths are rational-place invariants. Perturb labels
by small integer multiples of a nonzero seed to temper each
pair difference: avoid the unique possible spike, and budget
remaining depths with the low-height step.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

open Classical Fintype

variable {E : Env} (J : Job E)

private abbrev Haze (E : Env) := Option ↥E.bad

private def meter : Haze E → Pt → ℝ
  | none, P => ‖P‖
  | some p, P =>
    if h : Nonempty (ℂ ≃+* Cp p.val) then E.rho (.fin h.some) P else 0

private lemma haze_card : card (Haze E) ≤ 2 * J.k := by
  rw [card_option,Fintype.card_coe]
  have := E.C_dom
  have := J.large
  have := J.k_pos
  omega

private lemma meter_covers {v} (h : ¬ J.Fair v) :
    ∃ p : Haze E, ∀ P ∈ E.seed, meter p P = E.rho (J.world v) P := by
  rcases v with e|⟨p,e⟩
  · exact ⟨none,fun P hp ↦ by rw [meter,world,E.rho_inf,E.seed_fixed _ _ hp]⟩
  have hp : p ∈ E.bad := by_contra fun a ↦ h ⟨_,a,e,rfl⟩
  refine ⟨some ⟨p,hp⟩,fun P m ↦ ?_⟩

  rw [meter,dite_eq_left (show Nonempty (ℂ ≃+* Cp p) from ⟨J.fin e⟩)]
  obtain ⟨x,hx⟩ := E.seed_x m
  rw [world,Model.rho,Model.rho,←hx]
  have e' (g : ℂ ≃+* Cp p) : (World.fin g).v x = ‖(x : Cp p)‖ := by
    change ‖g _‖ = _
    rw [map_ratCast]
  simp [e']

variable {B : ℝ}

lemma bulk (x y : ℝ) : x+y ≤ 2 * max x y := by rw [two_mul]; gcongr <;> simp

private lemma avoid_meter (bk : (J.k:ℝ) ≤ B)
    {T : Type*} (f : T → Pt)
    (mem : ∀ b, f b ∈ E.seed)
    (sep : Function.Injective f)
    (cost : ∀ a b, E.height (f a - f b) ≤ B^24)
    (minim : Haze E → T)
    (hmin : ∀ p b, meter p (f (minim p)) ≤ meter p (f b))
    (a) (ha : ∀ p, a ≠ minim p) :
    J.Tempered (B^32) (f a) := by
  let X p := f a - f (minim p)
  have m p : X p ∈ J.full :=
    E.seed_le_level _ (E.seed.sub_mem (mem _) (mem _))
  have n p : X p ≠ 0 := sub_ne_zero.mpr (sep.ne (ha p))
  have pos p := J.depth_nonneg (m p) (n p)
  refine ⟨∑ p, J.depth (X p), Finset.sum_nonneg (fun _ _ ↦ pos _), ?_,?_⟩
  · rw [Divisor.deg_sum]
    refine (Finset.sum_le_card_nsmul _ _ (B^25) ?_).trans ?_

    · intro p _
      rw [depth_deg]
      have h : E.height (X p) ≤ B ^ 24 := cost ..
      have p0 : (J.postage 0).deg ≤ (J.k:ℝ)^7 := by simpa using J.postage_deg 0
      apply (bulk ..).trans
      mist only [bk,J.k_large,p0,h]
    · rw [nsmul_eq_mul,Finset.card_univ]
      mist only [bk,J.k_large,J.haze_card]
  intro v vbad
  obtain ⟨p,hp⟩ := J.meter_covers vbad
  have lo := hmin p a
  rw [hp _ (mem _),hp _ (mem _)] at lo
  apply le_trans (Real.exp_le_exp.mpr (neg_le_neg
    (Finset.single_le_sum (fun p _ ↦ pos p) (Finset.mem_univ p) v)))
  apply (J.depth_lower (m p) (n p) v).trans
  unfold X
  mist only [lo]

variable {I : Type*} [Fintype I]

lemma temper (bk : (J.k:ℝ) ≤ B) (bi : (card I:ℝ) ≤ B)
    (z : I → Pt) (hz : ∀ i, z i ∈ E.seed) :
    ∃ s : I → Pt,
      (∀ i, s i ∈ E.seed) ∧ (∀ i, E.height (s i) ≤ B^18) ∧
      ∀ i j, i ≠ j → J.Tempered (B^32) (z i + s i - (z j + s j)) := by
  obtain ⟨R,r,pos,cost⟩ := E.small_seed
  let N := card I * card I * card (Haze E)
  have Nle : (N:ℝ) ≤ B^4 := by mist only [J.haze_card,bk,bi,J.k_large]
  let k (i : I) := (equivFin I i).val
  let s (a : Fin (N+1)) (i) := (a.val * k i) • R
  have sm a i : s a i ∈ E.seed := E.seed.nsmul_mem r _
  have cheap a i : E.height (s a i) ≤ B^18 := by
    unfold s
    rw [E.height_nsmul]

    mist only [cost,(equivFin I i).isLt, Nat.lt_succ_iff.mp a.isLt, J.large,Nle,J.k_large,bk,bi]
  have c2 a b i : E.height (s a i - s b i) ≤ 2 * (B^18 + B^18) :=
    (E.height_sub_le ..).trans (by gcongr; exact cheap ..; exact cheap ..)
  let f i j a := z i + s a i - (z j + s a j)
  choose minim hmin using fun i j (p : Haze E) ↦ Finite.exists_min (fun a ↦ meter p (f i j a))
  let sel : I × I × Haze E → Fin (N+1) := fun (i,j,p) ↦ minim i j p
  have hsel : ¬ Function.Surjective sel := by
    intro h
    have := card_le_of_surjective sel h
    rw [card_fin,card_prod,card_prod,←mul_assoc] at this
    exact Nat.not_succ_le_self N this
  rw [Function.Surjective] at hsel
  push Not at hsel
  obtain ⟨a,ha⟩ := hsel
  refine ⟨s a,sm a,cheap a, fun i j ne ↦
    J.avoid_meter bk (f i j) (fun b ↦
      E.seed.sub_mem (E.seed.add_mem (hz _) (sm ..)) (E.seed.add_mem (hz _) (sm ..)))
      ?_ ?_ (minim i j) (hmin i j) a (fun p ↦ (ha (i,j,p)).symm)⟩

  · intro b d eq
    by_contra hn
    have db : b.val ≠ d.val := fun h ↦ hn (Fin.ext h)
    have dk : k i ≠ k j := fun h ↦ ne ((equivFin I).injective (Fin.ext h))
    refine E.zsmul_ne_of_height pos (mul_ne_zero
      (sub_ne_zero.mpr (Nat.cast_injective.ne db))
      (sub_ne_zero.mpr (Nat.cast_injective.ne dk))) ?_
    rw [←sub_eq_zero.mpr eq]
    simp only [sub_mul,mul_sub,sub_smul,←Nat.cast_mul,natCast_zsmul,f,s]
    abel
  · intro b d
    rw [show f i j b - f i j d = (s b i - s d i) - (s b j - s d j) by unfold f; abel]
    apply (E.height_sub_le ..).trans
    have cmp : 16 * B^18 ≤ B^24 := by mist only [J.k_large,bk]
    linarith only [c2 b d i,c2 b d j,cmp]

end OAI.NumberTheory.RankCircuits.EC.Job
