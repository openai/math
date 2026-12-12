module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.MixedFamilies
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.LimitFiltration
import OAI.NumberTheory.Transcendence.Groups.RSys.Block
import OAI.NumberTheory.Transcendence.IteratedPeriods.OpposedFiltrationDegree
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action

/-!
# Mixed limits: Hodge numbers

Some static readings and count calculations on mixed Hodge
structures, also convergence restricted to coherent subquotients.
Uses `Groups.Hodge`, `Motion` (including earlier results
the iterated period criterion, `PeriodRelations/Four`).
Cf. also earlier the results on Hodge numbers in families
on preconnected (continuous torus action) families.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds

open Groups Matrix Module Filter Topology

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

namespace Counts

variable (M : MHS n)

open OAI.NumberTheory.PadicHodge

open DirectSum (part part_sup part_eq)

private lemma minus (A B C : ℤ × ℤ → Prop)
    (h : ∀ i, A i ↔ C i ∨ B i) (hd : ∀ i, C i → ¬ B i) :
    hdim (part M.piece A) - hdim (part M.piece B) = hdim (part M.piece C) := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq (part M.piece C) (part M.piece B)
  rw [(M.internal.part_disjoint hd).eq_bot, finrank_bot, add_zero, part_sup] at e
  rw [funext fun i => propext (h i)]
  unfold hdim
  rw [e, Nat.cast_add, add_sub_cancel_right]

lemma grF_piece (w p : ℤ) :
    hdim (grF M w p) = hdim (part M.piece fun i => i.1+i.2 = w ∧ p ≤ i.1) := by
  rw [grF_dim, M.W_eq, M.W_eq, M.F_eq, M.internal.part_inf, M.internal.part_inf]
  apply minus
  · intro i; omega
  · intro i; omega

lemma graded_piece (p q : ℤ) :
    graded M p q = finrank ℂ (M.piece (p,q)) := by
  suffices hdim (double M (p+q) p) = hdim (M.piece (p,q)) by
    unfold hdim at this
    unfold graded
    exact_mod_cast this
  rw [double_dim, grF_piece, grF_piece, ← part_eq M.piece (p,q)]
  apply minus
  · rintro ⟨x,y⟩; simp only [Prod.mk.injEq]; omega
  · rintro ⟨x,y⟩; simp only [Prod.mk.injEq]; omega

lemma sum_gr (a b : ℤ) (ha : M.F a = ⊤) (hb : M.F (b+1) = ⊥) :
    2 * ∑ i ∈ Finset.Ico a b, hdim (M.F (i+1)) =
      ∑ᶠ w : ℤ, (w-2*a) * hdim (gr M w) := by
  let c := max a (b+1)
  have kill (i) (hi : b+1 ≤ i) : M.F i = ⊥ :=
    bot_unique ((M.opposed.antiF hi).trans hb.le)
  have h : Finset.Ico a b ⊆ Finset.Ico a c :=
    Finset.Ico_subset_Ico le_rfl (by unfold c; omega)
  rw [Finset.sum_subset h]
  · simpa only [gr_dim] using sumFormula M a c (le_max_left ..) ha (kill _ (le_max_right ..))
  · intro i hi hi'
    simp only [Finset.mem_Ico] at hi hi'
    rw [kill _ (by omega), hdim, finrank_bot, Nat.cast_zero]

end Counts

namespace HodgeConvergence

variable {I : Type*} {l : Filter I} {X : I → MHS n} {Y : I → MHS m}
  {M : MHS n} {N : MHS m}

lemma along {J : Type*} {r : Filter J} {f : J → I} (h : HodgeConvergence l X M)
    (hf : Tendsto f r l) : HodgeConvergence r (X ∘ f) M where
  wt := hf.eventually h.wt
  beam p v hv := by
    obtain ⟨s, hs, sm⟩ := h.beam p v hv
    exact ⟨s ∘ f, hs.comp hf, hf.eventually sm⟩

lemma congr {Y : I → MHS n} (h : HodgeConvergence l X M) (e : X =ᶠ[l] Y) :
    HodgeConvergence l Y M where
  wt := by filter_upwards [h.wt, e] with i hi ei; rwa [← ei]
  beam p v hv := by
    obtain ⟨s, hs, sm⟩ := h.beam p v hv
    exact ⟨s, hs, by filter_upwards [sm, e] with i hi ei; rwa [← ei]⟩

lemma dual (h : HodgeConvergence l X M) :
    HodgeConvergence l (fun i => (X i).dual) M.dual where
  wt := by
    filter_upwards [h.wt] with i hi
    funext w
    rw [MHS.dual_W, MHS.dual_W, hi]
  beam p v hv := by
    obtain ⟨g, lim, hg⟩ := h.exists_grading_transport
    refine ⟨fun i => (glDual (g i)).val *ᵥ v, ?_, ?_⟩
    · have c : Continuous (fun x : GL n ℂ => (glDual x).val *ᵥ v) :=
        (Units.continuous_val.comp continuous_glDual).matrix_mulVec continuous_const
      simpa using! (c.tendsto 1).comp lim
    · filter_upwards [hg] with i hi
      have e : glSub (g i) (M.F (1-p)) = (X i).F (1-p) := by
        rw [M.F_eq, (X i).F_eq, glSub_eq_map]
        apply hi
      rw [MHS.dual_F, ← e, dotPerp_glSub, glSub_eq_map]
      exact ⟨v,hv,rfl⟩

lemma epi (h : HodgeConvergence l X M) {f : Matrix m n ℂ}
    (he : Function.Surjective f.mulVec) (h0 : M.IsHom N f)
    (hf : ∀ᶠ i in l, (X i).IsHom (Y i) f) :
    HodgeConvergence l Y N := by
  have hr : f.mulVecLin.range = ⊤ := LinearMap.range_eq_top.mpr he
  constructor
  · filter_upwards [hf, h.wt] with i hi hw
    funext w
    have a := hi.strictW w
    rw [hw, h0.strictW, hr, top_inf_eq, top_inf_eq] at a
    exact a.symm
  intro p v hv
  have s := h0.strictF p
  rw [hr, top_inf_eq] at s
  rw [← s] at hv
  obtain ⟨w,hw,rfl⟩ := hv
  obtain ⟨s,lim,mem⟩ := h.beam p w hw
  refine ⟨f.mulVecLin ∘ s, f.mulVecLin.continuous_of_finiteDimensional.continuousAt.tendsto.comp lim, ?_⟩
  filter_upwards [mem, hf] with i hi hfi
  exact hfi.map_F p ⟨_,hi,rfl⟩

lemma mono (h : HodgeConvergence l Y N) {f : Matrix m n ℂ}
    (hm : Function.Injective f.mulVec) (h0 : M.IsHom N f)
    (hf : ∀ᶠ i in l, (X i).IsHom (Y i) f) :
    HodgeConvergence l X M := by
  have : HodgeConvergence l (fun i => (X i).dual) M.dual :=
    h.dual.epi (msurj_transpose.mpr hm) (Motion.dual_hom h0) (hf.mono fun _ => Motion.dual_hom)
  simpa only [MHS.dual_dual] using this.dual

end HodgeConvergence

namespace Counts

open OAI.NumberTheory.PadicHodge

lemma equal {I : Type*} {l : Filter I} {X : I → MHS n} {M : MHS n}
    (h : HodgeConvergence l X M) :
    ∀ᶠ i in l, Equal M (X i) := by
  filter_upwards [h.wt, h.numbersF, h.numbersWF, h.numbers] with i w f b d
  refine ⟨w, fun p => by simp only [hdim, f], fun j p => by simp only [hdim, b], ?_⟩
  intro p q
  rw [graded_piece, graded_piece]
  rw [← DirectSum.part_eq (X i).piece, ← DirectSum.part_eq M.piece]
  apply d

end Counts

namespace Surf

open OAI.NumberTheory.Transcendence.MumfordTate.Spec

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {B : Pairing n} {w : ℤ} {T : Mat n} {r : ℝ} {f : E → ℂ → Filtration n} {x : E}

omit [FiniteDimensional ℂ E] in
lemma limits [Tide] (h : Surf B w T r f x) (hu : IsNilpotent (T - 1)) :
    ∃ M : E → MHS n, ∀ᶠ y in 𝓝 x, Limit w T (f y) (M y) := by
  have e := h.mono fun y hy => Tide.exists_limit hy.1 hu
  exact (eventually_iff_exists_mem.mp e).elim fun s ⟨hs,hx⟩ => by
    have : Nonempty (MHS n) := ⟨(e.self_of_nhds).choose⟩
    choose! M hM using hx
    exact ⟨M, (eventually_mem_set.mpr hs).mono hM⟩

lemma motion [Tide] (h : Surf B w T r f x)
    {M : E → MHS n} (hm : ∀ᶠ y in 𝓝 x, Limit w T (f y) (M y)) :
    Motion M x where
  wt := hm.mono fun _ hy => funext fun i =>
    (hy.weight i).trans (hm.self_of_nhds.weight i).symm
  horizontal := (Tide.beach h hm).1

lemma hodgeConvergence [Tide] (h : Surf B w T r f x)
    {I : Type*} {l : Filter I} {b : I → E} (hb : Tendsto b l (𝓝 x))
    {X : I → MHS n} {M : MHS n}
    (hx : Limit w T (f x) M)
    (hm : ∀ᶠ i in l, Limit w T (f (b i)) (X i)) :
    HodgeConvergence l X M := by
  obtain ⟨g,hg⟩ := h.limits hx.unip
  rw [Tide.unique hx hg.self_of_nhds]
  refine ((h.motion hg).hodgeConvergence.along hb).congr ?_
  filter_upwards [hb.eventually hg, hm] with i hi hmi
  exact Tide.unique hi hmi

end Surf

end OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds
