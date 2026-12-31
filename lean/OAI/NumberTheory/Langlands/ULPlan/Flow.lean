module

public import OAI.NumberTheory.Langlands.ULPlan.SeqSub
public import OAI.CategoryTheory.Langlands.PiQLinear
public import OAI.NumberTheory.Langlands.ArrayScale
public import OAI.NumberTheory.Langlands.ScoreLimit

/-!
# Passing array cuts along a limit functor

Given an exact functor from admissible sequences sending length to its
(scaled) limit along the ultrafilter, get `RankLimit`s on objects and
arrays. Preserve Array constructions, hence also on score limits where
they exist.
-/

@[expose] public section

noncomputable section

open Filter hiding map_sup map_inf map_top map_bot
open scoped Topology

namespace OAI.NumberTheory.Langlands.ULPlan

private theorem array_def {C D : Ac} [Abel C] [Abel D] (f : AF C D)
    {J : Type*} [Finite J] {X : C} (s : Sb (copies J X)) :
    f.arraySb s = (f.copiesIso J X).sub (f.sub s) := rfl

variable {I : Type*} {U : UFrame I} {C : I → Ac} [∀ i, Abel (C i)]
  {D : Ac} [Abel D]
  (P : ULPlan U C)

section

variable {J : Type*} [Finite J] (X : P.Seq)

def arraySub :
    (∀ i, Sb (copies J (P.eval i X))) ≃o Sb (copies J X) :=
  let e := fun i => ((P.eval i).copiesIso J X).sub.symm
  OrderIso.trans
    { Equiv.piCongrRight (fun i => (e i).toEquiv) with
      map_rel_iff' := forall_congr' (fun i => (e i).le_iff_le) }
    (P.seqSub _)

@[simp] theorem eval_arraySub (s : ∀ i, Sb (copies J (P.eval i X))) (i : I) :
    (P.eval i).arraySb (P.arraySub X s) = s i :=
  congrFun ((P.arraySub X).symm_apply_apply s) i

theorem array_ext (s t : Sb (copies J X))
    (h : ∀ i, (P.eval i).arraySb s = (P.eval i).arraySb t) : s = t :=
  (P.arraySub X).symm.injective (funext h)

end

variable [∀ i, Measured (C i)] [Measured D]

structure Flow (f : AF P.Seq D) (c : I → ℝ) : Prop where
  exact : f.Exact
  nonneg : ∀ᶠ i in U.f, 0 ≤ c i
  len_lim (X : P.Seq) :
    Tendsto (fun i => c i * len (C i) (P.eval i X)) U.f (𝓝 (len D (f X)))

namespace Flow

variable {P} {f : AF P.Seq D} {c : I → ℝ} (h : P.Flow f c)

private theorem rk_aux {C D : Ac} [Abel C] [Abel D] [Measured D]
    {f : AF C D} (hf : f.Exact) {X : C} (s : Sb X) :
    rk (f.sub s) = len D (f s.obj) :=
  (len D).rk_monic (hf.map_monic s.incl_monic)

include h in
theorem tendsto_rk {X : P.Seq} (s : Sb X) :
    Tendsto (fun i => c i * rk ((P.eval i).sub s)) U.f (𝓝 (rk (f.sub s))) := by
  simp only [rk_aux (P.eval_exact _), rk_aux h.exact]
  exact h.len_lim s.obj

def limit (X : P.Seq) :
    RankLimit U (fun i => Sb (P.eval i X)) c (Sb (f X)) where
  toFun s := f.sub (P.seqSub X s)
  map_sup' x y := by rw [map_sup, h.exact.sub_sup]
  map_inf' x y := by rw [map_inf, h.exact.sub_inf]
  map_top' := by rw [map_top]; simp
  map_bot' := by rw [map_bot]; simp
  nonneg := h.nonneg
  tendsto_rk' s := by simpa using h.tendsto_rk (P.seqSub X s)

variable {J K L : Type*} [Finite J] [Finite K] [Finite L]

include h in
theorem tendsto_rk_array {X : P.Seq} (s : Sb (copies J X)) :
    Tendsto (fun i => c i * rk ((P.eval i).arraySb s)) U.f
      (𝓝 (rk (f.arraySb s))) := by
  simp only [array_def, IsoA.rk_sub]
  exact h.tendsto_rk s

def array (J : Type*) [Finite J] (X : P.Seq) :
    RankLimit U (fun i => Sb (copies J (P.eval i X))) c (Sb (copies J (f X))) where
  toFun s := f.arraySb (P.arraySub X s)
  map_sup' x y := by simp only [map_sup, array_def, h.exact.sub_sup]
  map_inf' x y := by simp only [map_inf, array_def, h.exact.sub_inf]
  map_top' := by simp [array_def]
  map_bot' := by simp [array_def]
  nonneg := h.nonneg
  tendsto_rk' s := by simpa using h.tendsto_rk_array (P.arraySub X s)

theorem array_apply {X : P.Seq} (s : ∀ i, Sb (copies J (P.eval i X))) :
    h.array J X s = f.arraySb (P.arraySub X s) := rfl

variable {X : P.Seq}

theorem array_tile (s : ∀ i, Sb (copies J (P.eval i X))) (e : K ≃ L × J) :
    (h.array K X) (fun i => (s i).tile e) = (h.array J X s).tile e := by
  rw [array_apply, array_apply, ← AF.arraySb_tile]
  apply congrArg
  apply P.array_ext
  intro i
  rw [eval_arraySub, AF.arraySb_tile, eval_arraySub]

theorem array_onCut [∀ i, QLinear (C i)] [QLinear D]
    (s : ∀ i, Sb (copies J (P.eval i X))) (g : MatIso J K) :
    (h.array K X) (fun i => g.onCut (s i)) = g.onCut (h.array J X s) := by
  rw [array_apply, array_apply, ← AF.arraySb_onCut]
  apply congrArg
  apply P.array_ext
  intro i
  rw [eval_arraySub, AF.arraySb_onCut, eval_arraySub]

variable [∀ i, LengthComplete (C i)] [LengthComplete D]
  {F : ∀ i, Score (Sb (copies J (P.eval i X)))} {G : Score (Sb (copies J (f X)))}

theorem hasScore_tile (hs : (h.array J X).HasScore F G) (e : K ≃ L × J) :
    (h.array K X).HasScore (fun i => (F i).tile e) (G.tile e) := by
  constructor
  · intro t
    simpa only [Score.gt_tile, Score.ge_tile, array_tile] using!
      (Sb.tileHom _ e).monotone (hs.lower t)
  · intro t
    simpa only [Score.ge_tile, array_tile] using!
      (Sb.tileHom _ e).monotone (hs.upper t)

theorem hasScore_replicate (hs : (h.array J X).HasScore F G) (K : Type*) [Finite K] :
    (h.array (K × J) X).HasScore (fun i => (F i).replicate K) (G.replicate K) :=
  h.hasScore_tile hs _

theorem hasScore_act [∀ i, QLinear (C i)] [QLinear D]
    (hs : (h.array J X).HasScore F G) (g : MatIso J K) :
    (h.array K X).HasScore (fun i => g.act (F i)) (g.act G) := by
  constructor
  · intro t
    simpa only [MatIso.gt_act, MatIso.ge_act, array_onCut] using!
      (g.iso _).sub.monotone (hs.lower t)
  · intro t
    simpa only [MatIso.ge_act, array_onCut] using!
      (g.iso _).sub.monotone (hs.upper t)

end Flow
end OAI.NumberTheory.Langlands.ULPlan
