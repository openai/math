module
public import OAI.NumberTheory.Langlands.FundamentalCurve.SeeOps
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.MeterCompare
import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Pull

/-! # Transport of readings after deletion -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve
open CategoryTheory Sites PrimeSpectrum

variable {k : Type} [Field k] {B C : CommAlgCat.{0} k} {U : SpecOpen B} {V : SpecOpen C}

theorem Trop.ManyUnits.exists_basic (h : Trop.ManyUnits k C) (g : B ⟶ C)
    (hg : Reg.Lands g U) : ∃ x, basicOpen x ≤ U ∧ IsUnit (g x) := by
  let ι := {x : B // basicOpen x ≤ U}
  have hcov : Set.univ ⊆ ⋃ x : ι, (basicOpen (g x.1) : Set (PrimeSpectrum C)) := by
    intro p hp
    have hp' : comap g.hom.toRingHom p ∈ (U : Set (PrimeSpectrum B)) := hg hp
    obtain ⟨_, ⟨x,rfl⟩, hx, hx'⟩ :=
      isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp' U.2
    exact Set.mem_iUnion.mpr ⟨⟨x,hx'⟩,hx⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => (basicOpen _).2) hcov
  let e := (Fintype.equivFin t).symm
  let x := fun i => (e i).1.1
  have hu : Ideal.span (Set.range fun i => g (x i)) = ⊤ := by
    rw [← iSup_basicOpen_eq_top_iff]
    refine top_unique fun p hp => ?_
    obtain ⟨y,hy,hpy⟩ := Set.mem_iUnion₂.mp (ht hp)
    obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, by simpa only [x,hi] using! hpy⟩
  obtain ⟨c,hc⟩ := (h _ _ hu).nonempty
  refine ⟨∑ i, c ^ i.val • x i, ?_, ?_⟩
  · intro p hp
    by_contra hn
    apply hp
    apply p.asIdeal.sum_mem
    intro i _
    rw [Algebra.smul_def]
    apply Ideal.mul_mem_left
    by_contra hi
    exact hn ((e i).1.2 hi)
  · change IsUnit (g.hom _)
    simp only [map_sum, map_smul]
    exact hc

namespace Reading

open HeckeLFunctions RingTheory.Langlands

variable {L L' : Type} [Ring L] [Algebra k L] [Ring L'] [Algebra k L']
  {r : Reading k L B} {r' : Reading k L' C}

lemma sees_of_basic {x} (hx : basicOpen x ≤ U) (hd : x ∈ r.denom) : r.Sees U :=
  (Orders.lands_basic r.toLocal ((r.inc_isUnit_iff x).mpr hd)).trans (preim_mono _ hx)

lemma Sees.exists_basic {m : Meter k L} [m.Regular] (h : r.Sees U) (hr : r.OK m) :
    ∃ x, basicOpen x ≤ U ∧ x ∈ r.denom := by
  obtain ⟨x,hx,hu⟩ := hr.manyUnits.exists_basic r.toLocal h
  exact ⟨x,hx,(r.inc_isUnit_iff x).mp hu⟩

lemma eval_see_map (h : r.Sees U) (h' : r'.Sees V)
    (g : B ⟶ C) (hg : V ≤ preim g.hom.toRingHom U)
    (hd : ∀ x, x ∈ r.denom → g x ∈ r'.denom)
    (f : L →ₐ[k] L') (i j) (he : ∀ x, r'.eval j (g x) = f (r.eval i x))
    (x) :
    (r'.see h').eval j (Reg.pullO g hg x) = f ((r.see h).eval i x) := by
  obtain ⟨a, ha⟩ := LocalizationNC.exists_lift r.Local
    (f := r'.inc.comp g.hom) (fun y : r.denom => (inc_isUnit_iff _).mpr (hd y y.2))
  let s : r.localAlg ⟶ r'.localAlg := CommAlgCat.ofHom a
  have e : r.toLocal ≫ s = g ≫ r'.toLocal := by ext; exact ha _
  have e' : Reg.evalO r.toLocal h ≫ s = Reg.pullO g hg ≫ Reg.evalO r'.toLocal h' := by
    rw [Reg.pullO_evalO, Reg.evalO_comp]
    exact Reg.congr_evalO e
  have hh : (r'.localize.eval j).comp a = f.comp (r.localize.eval i) := by
    rw [LocalizationNC.ext_iff r.denom]
    intro y
    rw [AlgHom.comp_apply, ha, AlgHom.comp_apply, AlgHom.comp_apply]
    change r'.localize.eval j (r'.inc (g y)) = f (r.localize.eval i (r.inc y))
    rw [localize_inc, localize_inc, he]
  rw [eval_see, eval_see, ← ConcreteCategory.comp_apply, ← e', ConcreteCategory.comp_apply]
  exact DFunLike.congr_fun hh _

end Reading

namespace Pairing.Metering.Compares
open Forms

variable [Points k] {K L : Kit k} {m : Metering K} {m' : Metering L}
  {r : Reading k K.R B} {r' : Reading k L.R C}
  {g : B ⟶ C} {f : K.R →ₐ[k] L.R} {i : K.H →ₗᵢ[ℂ] L.H} {c : ℝ}

omit [Points k] in
lemma denom (h : Compares r r' g f c) (x) (hx : x ∈ r.denom) : g x ∈ r'.denom := by
  intro j
  rw [h.eval]
  exact (hx j).map f

lemma denom_of (h : Compares r r' g f c) (w : m.Compat m' f i)
    (x) (hx : g x ∈ r'.denom) : x ∈ r.denom := by
  intro j
  exact w.unit (h.ok.rat j x) (by rw [← h.eval]; exact hx j)

lemma sees (h : Compares r r' g f c) (w : m.Compat m' f i) (v' : m'.Valid)
    (hg : V ≤ preim g.hom.toRingHom U) (h' : r'.Sees V) : r.Sees U := by
  have := v'.regular
  obtain ⟨x,hx,hu⟩ := h.ok'.manyUnits.exists_basic (g ≫ r'.toLocal)
    (U := U) (h'.trans (preim_mono _ hg))
  exact Reading.sees_of_basic hx (h.denom_of w _ ((Reading.inc_isUnit_iff _).mp hu))

lemma see (h : Compares r r' g f c) (v : m.Valid) (v' : m'.Valid)
    (hg : V ≤ preim g.hom.toRingHom U) (hs : r.Sees U) (hs' : r'.Sees V) :
    Compares (r.see hs) (r'.see hs') (Reg.pullO g hg) f c where
  eval j := Reading.eval_see_map hs hs' g hg h.denom f j j (h.eval j)
  ok := by have := v.regular; exact h.ok.see _
  ok' := by have := v'.regular; exact h.ok'.see _
  weight := h.weight

end Pairing.Metering.Compares

namespace Pairing.Panel
open Forms

variable {n n' : ℕ} [NeZero n] [NeZero n'] {K L : Kit k}
  {b : Bunch K.G.Z n} {c : Bunch L.G.Z n'}
  {r : Shift K L b c} {F : Panel K b B} {G : Panel L c C} {g : B ⟶ C}

lemma Maps.compares (h : F.Maps G r g) (v : K.Valid) (v' : L.Valid) (p) :
    Metering.Compares (F.reading (r.act ∘ p)) (G.reading p) g r.wire (K.weight r.z) where
  eval _ := h.eval _
  ok := F.ok v _
  ok' := G.ok v' _
  weight _ := r.weight_le _

variable [Points k] {m : Metering K} {m' : Metering L}

theorem Slim.map {D ε} (h : F.Slim m U ε D) (v : m.Valid) (v' : m'.Valid)
    (a : F.Maps G r g) (w : r.Metered m m')
    (hg : V ≤ preim g.hom.toRingHom U) :
    G.Slim m' V (K.weight r.z * ε) (Trop.map (Reg.pullO g hg).hom D) := by
  intro p hp
  have c := a.compares v.toValid v'.toValid p
  have hs := c.sees w v' hg hp
  exact (c.see v v' hg hs hp).perp_le v v' w (h _ hs)

end Pairing.Panel

end OAI.NumberTheory.Langlands.FundamentalCurve
