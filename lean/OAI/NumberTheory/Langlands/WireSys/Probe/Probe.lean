module

public import OAI.NumberTheory.Langlands.WireSys.UL.ULHom
public import OAI.NumberTheory.Langlands.WireSys.ULExist
import OAI.NumberTheory.Langlands.RankPP.RankComplete

/-!
# Semantic probes, including finite wire expressions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

open Filter Topology

variable {C : Ac.{0}} [Tensor C] {S R T : WireSys C} {I J K : Type} {X Y : C}

/-- A test on a tuple of cuts. Includes finite PP expressions with cylinders. -/
structure Probe (A : K → C) (X : C) where
  eval (S : WireSys C) : (∀ k, S.pred (A k)) → S.pred X
  app_eval {S T : WireSys C} (f : S.Emb T) (p) : f (eval S p) = eval T (fun k => f (p k))
  cls_eval {I : Type} {S : I → WireSys C} {T : WireSys C} {U : UFrame I}
    (Q : UL U S T) (p : ∀ i k, (S i).pred (A k)) :
    Q.cls (fun i => eval (S i) (p i)) = eval T (fun k => Q.cls (fun i => p i k))

namespace Probe

variable {A : K → C}

attribute [simp] app_eval cls_eval

def var (k : K) : Probe A (A k) where
  eval _ p := p k
  app_eval _ _ := rfl
  cls_eval _ _ := rfl

@[simp] theorem eval_var (k : K) (p) : (var (A := A) k).eval S p = p k := rfl

def top : Probe A X where
  eval _ _ := ⊤
  app_eval _ _ := by simp
  cls_eval _ _ := by simp

@[simp] theorem eval_top (p) :
    (top : Probe A X).eval S p = ⊤ := rfl

def bot : Probe A X where
  eval _ _ := ⊥
  app_eval _ _ := by simp
  cls_eval _ _ := by simp

@[simp] theorem eval_bot (p) :
    (bot : Probe A X).eval S p = ⊥ := rfl

def inf (t u : Probe A X) : Probe A X where
  eval S p := t.eval S p ⊓ u.eval S p
  app_eval _ _ := by simp
  cls_eval _ _ := by simp

@[simp] theorem eval_inf (t u : Probe A X) (p) :
    (inf t u).eval S p = t.eval S p ⊓ u.eval S p := rfl

def sup (t u : Probe A X) : Probe A X where
  eval S p := t.eval S p ⊔ u.eval S p
  app_eval _ _ := by simp
  cls_eval _ _ := by simp

@[simp] theorem eval_sup (t u : Probe A X) (p) :
    (sup t u).eval S p = t.eval S p ⊔ u.eval S p := rfl

def map (f : Mor X Y) (t : Probe A X) : Probe A Y where
  eval S p := S.map f (t.eval S p)
  app_eval _ _ := by simp
  cls_eval _ _ := by simp

@[simp] theorem eval_map (f : Mor X Y) (t : Probe A X) (p) :
    (map f t).eval S p = S.map f (t.eval S p) := rfl

def pre (f : Mor Y X) (t : Probe A X) : Probe A Y where
  eval S p := S.pre f (t.eval S p)
  app_eval _ _ := by simp
  cls_eval _ _ := by simp

@[simp] theorem eval_pre (f : Mor Y X) (t : Probe A X) (p) :
    (pre f t).eval S p = S.pre f (t.eval S p) := rfl

def cyl (Y : C) (t : Probe A X) : Probe A (X ⊗ₒ Y) where
  eval S p := S.ten.cyl Y (t.eval S p)
  app_eval _ _ := by simp
  cls_eval _ _ := by simp

@[simp] theorem eval_cyl (Y : C) (t : Probe A X) (p) :
    (cyl Y t).eval S p = S.ten.cyl Y (t.eval S p) := rfl

theorem tendsto_rk (t : Probe A X) {U : UFrame I} {S : I → WireSys C}
    (Q : UL U S T) (e : R.Emb T)
    (p : ∀ i k, (S i).pred (A k)) (q : ∀ k, R.pred (A k))
    (h : ∀ k, e (q k) = Q.cls fun i => p i k) :
    Tendsto (fun i => rk (t.eval (S i) (p i))) U.f (𝓝 (rk (t.eval R q))) := by
  rw [← e.rk_app, app_eval]
  simp only [h, ← cls_eval]
  exact Q.tendsto_rk _

/-- Uniform rank convergence on totally bounded input tuples follows from
embedding the limit into ultraproducts. -/
theorem uniform [RankQuotients.{0}] [S.Complete] (t : Probe A X)
    (f : I → K → S.Emb T) (g : K → S.Emb R) (l : Filter I)
    (h : ∀ U : UFrame I, U.f ≤ l → ∀ V (Q : UL U (fun _ => T) V),
      ∃ e : R.Emb V, ∀ (k : K) (p : S.pred (A k)), e (g k p) = Q.cls (fun i => f i k p))
    {s : Set (∀ k, S.pred (A k))} (hs : TotallyBounded s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ p ∈ s, |rk (t.eval T (fun k => f i k (p k))) -
      rk (t.eval R (fun k => g k (p k)))| < ε := by
  apply mem_iff_ultrafilter.mpr
  intro u hu
  let U : UFrame I := ⟨u⟩
  change ∀ᶠ i in U.f, ∀ p ∈ s, _
  apply U.eventually_forall.mpr
  intro p
  apply Ultrafilter.eventually_imp.mpr
  intro hp
  obtain ⟨q, -, hq⟩ := (hs.closure.isCompact_of_isClosed isClosed_closure).ultrafilter_le_nhds'
    (u.map p) (hp.mono fun i hi => subset_closure hi)
  have ht (k) := tendsto_pi_nhds.mp (show Tendsto p U.f (𝓝 q) from hq) k

  obtain ⟨V, ⟨Q⟩⟩ := (bdd_const U T).exists_ul
  obtain ⟨W, ⟨P⟩⟩ := (bdd_const U R).exists_ul
  obtain ⟨e, he⟩ := h U hu V Q
  let x := fun k => g k (q k)
  have e₁ := t.tendsto_rk Q e (fun i k => f i k (p i k)) x (fun k => by
    rw [show x k = g k (q k) from rfl, he, Q.eq_iff]
    simpa using (tendsto_const_nhds (x := q k)).dist (ht k))
  have e₂ := t.tendsto_rk P P.diag (fun i k => g k (p i k)) x (fun k => by
    rw [P.diag_app, P.eq_iff]
    simpa [x] using (tendsto_const_nhds (x := q k)).dist (ht k))
  exact ((e₁.sub e₂).abs).eventually (gt_mem_nhds (by simpa))

end Probe
end OAI.NumberTheory.Langlands.WireSys
