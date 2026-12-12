module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Binary
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Pairing
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Graphs
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Combined
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.KummerArc

/-!
# Graph operations

The first graph flag on a doublet, with nonzero slope, gives
jumps on both components. A second graph flag then gives one with
the slope ratio.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open FormalFlags Groups Matrix
open scoped PowerSeries LaurentSeries

namespace FormalFlags.ModuleFlag

variable {K : Type} [Field K]

lemma graph_top (a : K⟦X⟧) {i : ℤ} (h : i ≤ 0) :
    graph a i = ⊤ :=
  ite_eq_left h

lemma graph_bot (a : K⟦X⟧) {i : ℤ} (h : 1 < i) :
    graph a i = ⊥ := by
  rw [graph, ite_eq_right (by omega), ite_eq_right (by omega)]

lemma mem_graph {a : K⟦X⟧} {v} :
    v ∈ graph a 1 ↔ v (.inr ()) = (a : K⸨X⸩) * v (.inl ()) := by
  rw [graph, ite_eq_right (by decide), ite_eq_left rfl, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r,rfl⟩
    simp [mul_comm]
  intro h
  refine ⟨v (.inl ()),?_⟩
  funext i; cases i <;> simp [h,mul_comm]

lemma mem_integral_graph {a : K⟦X⟧} {v} :
    v ∈ (graph a).integral 1 ↔ v (.inr ()) = a * v (.inl ()) := by
  rw [mem_integral, mem_graph]
  rw [← (FaithfulSMul.algebraMap_injective K⟦X⟧ K⸨X⸩).eq_iff,
    map_mul]
  rfl

lemma graph_comap {a : K⟦X⟧} (ha : (a : K⸨X⸩) ≠ 0) :
    (graph a).comap (matInl Unit Unit K⸨X⸩) = jump 0 := by
  funext i
  rcases lt_trichotomy i 1 with h | rfl | h
  · rw [comap, graph_top _ (by omega), jump, ite_eq_left (by omega), Submodule.comap_top]
  · rw [jump, ite_eq_right (by decide)]
    refine bot_unique fun v hv => Submodule.mem_bot _ |>.mpr ?_
    rw [mem_comap, mem_graph, matInl_mulVec] at hv
    funext _
    exact (mul_eq_zero.mp hv.symm).resolve_left ha
  rw [comap, graph_bot _ h, jump, ite_eq_right (by omega)]
  exact LinearMap.ker_eq_bot.mpr minj_matInl

lemma graph_map {a : K⟦X⟧} (ha : (a : K⸨X⸩) ≠ 0) :
    (graph a).map (matSnd Unit Unit K⸨X⸩) = jump 1 := by
  funext i
  rcases lt_trichotomy i 1 with h | rfl | h
  · rw [map, graph_top _ (by omega), jump, ite_eq_left h.le, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr msurj_matSnd
  · rw [jump, ite_eq_left le_rfl]
    refine top_unique fun v _ => mem_map.mpr ⟨Sum.elim (fun _ => v () / ↑a) v,?_,?_⟩
    · exact mem_graph.mpr (mul_div_cancel₀ _ ha).symm
    rw [matSnd_mulVec]; rfl
  rw [map, graph_bot _ h, jump, ite_eq_right (by omega), Submodule.map_bot]

end FormalFlags.ModuleFlag

open Function (Injective)

private def align (R : Type) [CommRing R] :
    Matrix (PairIx ⊕ PairIx) (Unit ⊕ PairIx) R :=
  fromRows
    (fromRows (matFst _ _ _) (matFst _ _ _ * matSnd Unit PairIx R))
    (fromRows (matFst _ _ _) (matSnd _ _ _ * matSnd Unit PairIx R))

private lemma align_mulVec {R : Type} [CommRing R] (x) :
    align R *ᵥ x = Sum.elim
      (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl))
      (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inr)) := by
  simp only [align, fromRows_mulVec, ← mulVec_mulVec, matFst_mulVec, matSnd_mulVec]
  rfl

private lemma align_injective {R : Type} [CommRing R] :
    Injective (align R).mulVec := by
  intro x y h
  rw [align_mulVec, align_mulVec] at h
  ext (i | (i|i))
  · exact congrFun h (.inl (.inl i))
  · exact congrFun h (.inl (.inr i))
  · exact congrFun h (.inr (.inr i))

private lemma map_align {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    (align R).map f = align S := by
  simp only [align, fromRows_map, Matrix.map_mul, map_matFst, map_matSnd]

open FormalFlags.ModuleFlag in
private lemma graph_ratio {K : Type} [Field K] {d : K⟦X⟧}
    (h : (d : K⸨X⸩) ≠ 0) (a : K⟦X⟧) :
    (((graph d).plus (graph (a*d))).comap (align _)).map (matSnd _ _ _) = graph a := by
  funext i
  rcases lt_trichotomy i 1 with hi | rfl | hi
  · have e : i ≤ 0 := by omega
    simp only [ModuleFlag.map, ModuleFlag.comap, plus, graph_top _ e]
    simp
    exact LinearMap.range_eq_top.mpr msurj_matSnd
  · ext x
    simp only [mem_map, mem_comap, mem_plus, mem_graph, align_mulVec,
      matSnd_mulVec, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, map_mul]
    constructor
    · rintro ⟨y,⟨r,s⟩,rfl⟩
      rw [Function.comp_apply, Function.comp_apply, s, r, mul_assoc]
    intro e
    refine ⟨Sum.elim (fun _ => x (.inl ()) / ↑d) x, ⟨?_, ?_⟩, rfl⟩
    · rw [Sum.elim_inr, Sum.elim_inl, mul_div_cancel₀ _ h]
    rw [Sum.elim_inr, Sum.elim_inl, mul_assoc, mul_div_cancel₀ _ h, e]
  simp only [ModuleFlag.map, ModuleFlag.comap, plus, graph_bot _ hi]
  simp
  rw [show LinearMap.ker (align K⸨X⸩).mulVecLin = ⊥ from
    LinearMap.ker_eq_bot.mpr align_injective, Submodule.map_bot]

variable {K : IntermediateField ℚ ℂ}
variable {T U : Slot 2 K Unit} {M V : Slot 2 K PairIx} {l : Bool}

-- Shared ratio recipe (with GraphsProof and DrizzleProof).
private lemma recipe [MarkedBaseChange] [Calendar] [IsAlgClosed K]
    (s : T.IsSum U M) (t : U.IsSum U V)
    {d : K⟦X⟧} (hd : d ≠ 0) (a : K⟦X⟧) :
    KummerArc.Recipe M V d a := by
  obtain ⟨P,p⟩ := M.exists_sum M
  obtain ⟨Q,q⟩ := T.exists_sum V
  have e : Q.Map P (align _) :=
    (q.fst.pairing (t.fst.comp q.snd) s).pairing
      (q.fst.pairing (t.snd.comp q.snd) s) p
  refine ⟨P, p, Q, _, _, e, q.snd, align_injective, msurj_matSnd, ?_⟩
  have h : (d : K⸨X⸩) ≠ 0 :=
    (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr hd
  simp only [castL, map_align, map_matSnd, graph_ratio h]

open FlagRules
private lemma recipe_grow {b : FlagRules K} {d a}
    (g : b.Grow M (ModuleFlag.graph d)) (f : b.Grow M (ModuleFlag.graph (a*d)))
    (r : KummerArc.Recipe M V d a) :
    b.Grow V (ModuleFlag.graph a) := by
  obtain ⟨P,h,Q,j,q,k,v,i,p,e⟩ := r
  rw [← e]
  exact ((g.plus f h).comap k i).map v p

namespace Slot.GenL

variable [IsAlgClosed K] [FlagMinimality]

lemma jumps_of_graph (s : T.IsSum U M) {a : K⟦X⟧} (ha : a ≠ 0)
    (g : M.GenL l (ModuleFlag.graph a)) :
    T.GenL l (ModuleFlag.jump 0) ∧ U.GenL l (ModuleFlag.jump 1) := by
  have h : (a : K⸨X⸩) ≠ 0 :=
    (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr ha
  have j := g.comap s.inl minj_matInl
  have k := g.map s.snd msurj_matSnd
  rw [castL, map_matInl, ModuleFlag.graph_comap h] at j
  rw [castL, map_matSnd, ModuleFlag.graph_map h] at k
  exact ⟨j,k⟩

lemma ratio [MarkedBaseChange] [Calendar] (s : T.IsSum U M) (t : U.IsSum U V)
    {d a : K⟦X⟧} (hd : d ≠ 0) (g : M.GenL l (ModuleFlag.graph d))
    (f : M.GenL l (ModuleFlag.graph (a*d))) :
    V.GenL l (ModuleFlag.graph a) := by
  exact (recipe_grow (growBase g) (growBase f) (recipe s t hd a)).gen (baseFits l)

lemma move {n : Type} [DecidableEq n] [Fintype n] {X Y : Slot 2 K n} {F}
    (f : X.GenL l F) (m : X.Map Y 1) :
    Y.GenL l F := by
  have := f.map m (msurj_of_rightInverse (Matrix.one_mul 1))
  rwa [castL, Matrix.map_one _ (map_zero _) (map_one _), ModuleFlag.map_one_mat] at this

end Slot.GenL

lemma FormalFlags.GraphSet.available [Calendar] [IsAlgClosed K] [FlagMinimality]
    {S : Set K⟦X⟧} (g : GraphSet l S)
    (u : U.IsUnit) (s : U.IsSum U V) {a} (ha : a ∈ S) :
    V.GenL l (ModuleFlag.graph a) := by
  obtain ⟨T,M,t,r,f⟩ := g.gen a ha
  have q : (base K l).HasGraph a := ⟨T, M, t, r, growBase f⟩
  exact (q.grow u s).gen (baseFits l)

lemma FormalFlags.Rich.not_morphism [IsAlgClosed K] {S : Set K⟦X⟧} (rich : Rich S)
    (U : Slot 2 K Unit) :
    ∃ a ∈ S, (¬ U.Map U (PowerSeries.constantCoeff a • (1 : Matrix Unit Unit K))) ∧
      (¬ ∃ M, U.Map U M ∧ castA M = a • (1 : Matrix Unit Unit K⟦X⟧)) := by
  obtain ⟨z,e⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by decide : 0 < 2)
  obtain ⟨a,ha,he⟩ := rich.onto z
  refine ⟨a,ha,?_⟩
  rw [he]
  suffices h : ¬ U.Map U (z • (1 : Matrix Unit Unit K)) by
    refine ⟨h,?_⟩
    rintro ⟨M,m,k⟩
    refine h ((?_ : M = z • (1 : Matrix Unit Unit K)) ▸ m)
    ext ⟨⟩ ⟨⟩
    simpa [castA,he] using congrArg PowerSeries.constantCoeff (congr($k () ()))
  intro h
  have t : h.β.map (algebraMap ℚ ℂ) = algebraMap K ℂ z • (1 : Matrix Unit Unit ℂ) := by
    apply mat_cancel_right (msurj_gl U.period)
    rw [← h.comm, Matrix.smul_mul, Matrix.one_mul]
    ext ⟨⟩ ⟨⟩
    simp [Matrix.mul_apply, mul_comm]
  have v : algebraMap ℚ ℂ (h.β () ()) = algebraMap K ℂ z := by
    simpa using congr($t () ())
  have r : h.β () () ^ 2 = -1 := by
    apply (algebraMap ℚ ℂ).injective
    rw [map_pow, v, ← map_pow, e]
    simp
  linarith only [r, sq_nonneg (h.β () ())]

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
