module

public import OAI.NumberTheory.Langlands.LatticeModifications.DownPath.Down
import OAI.NumberTheory.Langlands.HasRankExact
import OAI.NumberTheory.Langlands.IsBC.LiftEquiv

/-!
# Returning modulo an error parameter

The downward path length argument modulo e. Does not require regularity of e.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.DownPath

variable {R B V : Type} [CommRing R] [CommRing B] [AddCommGroup V] [Module R V]
  {m : ℕ} {z : R} {π : R →+* B} {r : Fin m → ℕ} {X : Fin (m+1) → Submodule R V}
  (H : Leg z π) (e : R)

section
variable {D : Type} [CommRing D] {q : B →+* D}
  (hq : RingHom.ker q = Ideal.span {π e})
  {P : Type} [AddCommGroup P] [Module D P]

local notation "ρ" => RingHom.comp q π

include hq in
private lemma kill_e : ρ e = 0 :=
  show q (π e) = 0 from RingHom.mem_ker.mp (hq.symm ▸ Ideal.subset_span rfl)

private lemma divis {N : Type} [AddCommGroup N] [Module B N] (hp : FiniteProjective B N)
    (x : N) (hs : RingHom.ker q = Ideal.span {π e}) (h : toChange q N x = 0) :
    ∃ t, π e • t = x := by
  have hk := (isBC_toChange ..).mem_ker_smul hp h
  rw [hs,Submodule.ideal_span_singleton_smul] at hk
  obtain ⟨t,-,ht⟩ := hk
  exact ⟨t,ht⟩

include H

include hq in
private lemma cut {L M : Submodule R V} {n : ℕ}
    (h : IsModification z π n L M) (x : L)
    (hx : toChange q _ (stepQuot π L M x) = 0) :
    ∃ y : L, (x : V) + e • y.val ∈ M := by
  obtain ⟨u,hu⟩ := divis e h.hasRank.toFiniteProjective _ hq hx
  obtain ⟨t,rfl⟩ := surjective_stepQuot H u
  exact ⟨-t,(stepQuot_eq_zero H h.smul_mem (x+e • -t)).mp (by
    rw [map_add,map_smulₛₗ,map_neg,smul_neg,hu,add_neg_cancel])⟩

private lemma span {L M : Submodule R V} {n : ℕ}
    (h : IsModification z π n L M) (f : L →ₛₗ[ρ] P) :
    ∃ a : Change q (StepQuot π L M) →ₗ[D] P, ∀ x, ∃ y : M,
      f x = a (toChange q _ (stepQuot π L M x)) + f ⟨y, h.le y.2⟩ := by
  have := h.hasRank.projective
  obtain ⟨s, hs⟩ := Module.projective_lifting_property _ LinearMap.id
    (stepKernel π L M).mkQ_surjective
  have : RingHomCompTriple π q ρ := ⟨rfl⟩
  let g := (isBC_toChange π L).liftₛₗ q f
  refine ⟨(isBC_toChange q _).lift (g.comp s), fun x => ?_⟩
  obtain ⟨t, ht⟩ := H.surj_change (s (stepQuot π L M x))
  have hs' : stepQuot π L M t = stepQuot π L M x := by
    rw [stepQuot, LinearMap.comp_apply, ht]
    exact DFunLike.congr_fun hs _
  have hxt : (↑(x - t) : V) ∈ M :=
    (stepQuot_eq_zero H h.smul_mem _).mp (by rw [map_sub, hs', sub_self])
  refine ⟨⟨_, hxt⟩, ?_⟩
  change _ = _ + f (x - t)
  rw [IsBC.lift_apply,LinearMap.comp_apply, ← ht, show g (toChange π L t) = f t by simp [g],
    map_sub, add_sub_cancel]

include hq

private lemma snug (h : DownPath z π r X) (hp : HasRank D P (∑ i, r i)) (i : Fin (m+1))
    {Q : Type} [AddCommGroup Q] [Module D Q] (hQ : HasRank D Q (Fin.partialSum r i))
    (g : Q →ₗ[D] P) (f : X i →ₛₗ[ρ] P)
    (kill : ∀ x : X i, (x : V) ∈ X (Fin.last m) → f x = 0)
    (surj : ∀ p, ∃ t x, g t + f x = p) :
    ∀ t x, g t + f x = 0 → t = 0 ∧
      ∃ y ∈ X i, (x : V) + e • y ∈ X (Fin.last m) := by
  induction i using Fin.reverseInduction generalizing Q with
  | last =>
    rw [FlagShape.sum_last] at hQ
    have hinj := hQ.injective_of_surjective hp (f := g) (fun p => by
      obtain ⟨t, x, h⟩ := surj p
      rw [kill x x.2, add_zero] at h
      exact ⟨t, h⟩)
    intro t x ht
    rw [kill x x.2,add_zero] at ht
    exact ⟨hinj (ht.trans (map_zero _).symm),0,zero_mem _,by rw [smul_zero,add_zero]; exact x.2⟩
  | cast i ih =>
    obtain ⟨a, ha⟩ := span H (h i) f
    let s (x) := toChange q _ (stepQuot π (X i.castSucc) (X i.succ) x)
    let f' := f.comp (Submodule.inclusion (h i).le)
    have sub (p t x) (h : g t + f x = p) :
        ∃ y, g.coprod a (t, s x) + f' y = p := by
      obtain ⟨y, hy⟩ := ha x
      exact ⟨y, by rw [← h, hy, ← add_assoc]; rfl⟩

    have hq' := (h i).hasRank.baseChange (isBC_toChange q _)
    specialize ih (by rw [Fin.partialSum_succ]; exact hQ.prod hq') (g.coprod a) f'
      (fun x hx => kill _ hx)
      (fun p => by obtain ⟨t, x, hx⟩ := surj p; exact ⟨_, sub p t x hx⟩)
    intro t x hx
    obtain ⟨y, hy⟩ := sub 0 t x hx
    have ht := (ih _ _ hy).1
    have hh : s x = 0 := congrArg Prod.snd ht
    obtain ⟨w,hw⟩ := cut H e hq (h i) x hh
    obtain ⟨u,v,hv,hvv⟩ := ih (t, 0) ⟨_,hw⟩ (by
      change g t + a 0 + f (x + e • w) = 0
      rw [map_add,map_smulₛₗ,kill_e e hq,zero_smul,map_zero,add_zero,add_zero,hx])
    refine ⟨congrArg Prod.fst u,w.val + v,add_mem w.2 ((h i).le hv),?_⟩
    rw [smul_add,← add_assoc]
    exact hvv

private lemma tuck (sur : Function.Surjective q)
    (h : DownPath z π r X) (hr : HasRank R (X 0) (∑ i, r i))
    (hs : ∀ x ∈ X (Fin.last _), ∃ a ∈ X 0, ∃ b ∈ X 0, x = e • a + z • b)
    (x) (hx : x ∈ X 0) : ∃ y ∈ X 0, z • x + e • y ∈ X (Fin.last _) := by
  have hip := isBC_toChange ρ (X 0)
  have hz : ρ z = 0 := by rw [RingHom.comp_apply,H.zero,map_zero]
  have ht : HasRank D (Empty → D) (Fin.partialSum r 0) := by
    simpa using HasRank.pi D Empty
  exact (snug H e hq h (hr.baseChange hip) 0 ht 0 _
    (fun x hx => by
      obtain ⟨a,ha,b,hb,he⟩ := hs _ hx
      have : x = e • (⟨a,ha⟩ : X 0) + z • (⟨b,hb⟩ : X 0) := Subtype.ext he
      rw [this,map_add,map_smulₛₗ,map_smulₛₗ,hz,kill_e e hq,zero_smul,zero_smul,add_zero])
    (fun t => by
      obtain ⟨y,hy⟩ := hip.surjective_of_ringHom (sur.comp H.surjective) t
      exact ⟨0,y,by simpa⟩)
    0 (z • ⟨x,hx⟩) (by rw [map_zero,map_smulₛₗ,hz,zero_smul,add_zero])).2

end

include H in
lemma pin
    (h : DownPath z π r X) (hr : HasRank R (X 0) (∑ i, r i))
    (hs : ∀ x ∈ X (Fin.last _), ∃ a ∈ X 0, ∃ b ∈ X 0, x = e • a + z • b)
    (x) (hx : x ∈ X 0) : ∃ y ∈ X 0, z • x + e • y ∈ X (Fin.last _) :=
  tuck H e (Ideal.mk_ker ..) Ideal.Quotient.mk_surjective h hr hs x hx

end OAI.NumberTheory.Langlands.LatticeModifications.DownPath
