module

public import OAI.NumberTheory.Langlands.Spec
public import OAI.NumberTheory.Langlands.WireSys.AttainedBasic
import OAI.NumberTheory.Langlands.Obs.Metric
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Agreement with an exact embedding

Two specializations need not be determined by their values on generators.
But a specialization agreeing with an embedding on generators must coincide.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Spec
open scoped Ac

variable {C : Ac} [Tensor C] {S T : WireSys C} {X : C}
variable (f : S.Spec T) (g : S.Emb T)

theorem dist_sp_le (p q : S.pred X) : dist (f.sp p) (f.sp q) ≤ dist p q :=
  (f.obs.dist_sp_le p q).trans_eq (one_mul _)

theorem eq_of_le {p : S.pred X} (h : f.sp p ≤ g p) : f.sp p = g p :=
  eq_of_le_of_rk_ge h (by simp)

theorem eq_of_ge {p : S.pred X} (h : g p ≤ f.sp p) : f.sp p = g p :=
  (eq_of_le_of_rk_ge h (by simp)).symm

def eqLocus : S.Sub where
  mem p := f.sp p = g p
  top := by simp
  bot := by simp
  sup hp hq := f.eq_of_ge g (by rw [g.app_sup, ← hp, ← hq]; exact f.le_sp_sup ..)
  inf hp hq := f.eq_of_le g (by rw [g.app_inf, ← hp, ← hq]; exact f.sp_inf_le ..)
  map a _ hp := f.eq_of_ge g (by rw [g.app_map, ← hp]; exact f.le_sp_map ..)
  pre a _ hp := f.eq_of_le g (by rw [g.app_pre, ← hp]; exact f.sp_pre_le ..)
  cyl _ _ p hp := by rw [f.sp_cyl, g.app_cyl, hp]

@[simp] theorem mem_eqLocus {p : S.pred X} : (f.eqLocus g).mem p ↔ f.sp p = g p := Iff.rfl

theorem attainClosed_eqLocus : (f.eqLocus g).AttainClosed := by
  intro X p hp
  rw [mem_eqLocus]
  by_contra hn
  let ε := dist (f.sp p) (g p)
  obtain ⟨Y, q, hY, hq, d⟩ := hp (ε/2) (half_pos (dist_pos.mpr hn))
  rw [mem_eqLocus] at hq
  have hd : dist (f.sp p) (g p) * S.mass Y < ε * S.mass Y := by
    conv_lhs => rw [g.mass_eq, ← T.dist_cyl, ← f.sp_cyl, ← g.app_cyl]
    refine lt_of_le_of_lt (dist_triangle _ (f.sp q) _) ?_
    refine (add_le_add_left (f.dist_sp_le _ _) _).trans_lt ?_
    rw [hq, g.dist_app, dist_comm q]
    linarith
  exact lt_irrefl _ hd

theorem eq_of_mem_attain {U : S.Sub}
    (h : ∀ ⦃X⦄ ⦃p : S.pred X⦄, U.mem p → f.sp p = g p) {p : S.pred X}
    (hp : U.attain.mem p) : f.sp p = g p :=
  Sub.attain_le h (f.attainClosed_eqLocus g) hp

theorem ext_of_attain_top {U : S.Sub} (hu : U.attain = ⊤)
    (h : ∀ ⦃X⦄ ⦃p : S.pred X⦄, U.mem p → f.sp p = g p) : f = g.spec :=
  ext fun _ => f.eq_of_mem_attain g h (by rw [hu]; trivial)

theorem exists_lift {V : WireSys C} (e : V.Emb T)
    (h : ∀ {Y} (p : S.pred Y), ∃ q, e q = f.sp p) :
    ∃ d : S.Spec V, ∀ {Y} (p : S.pred Y), e (d.sp p) = f.sp p := by
  choose d hd using @h
  refine ⟨{ sp := d, sp_bot := ?_, sp_top := ?_, inc := ?_, rk_sp := ?_, sp_cyl := ?_ }, hd⟩
  · exact e.injective (by rw [hd]; simp)
  · exact e.injective (by rw [hd]; simp)
  · intro _ _ a p q hp
    rw [← e.app_le_app, e.app_map, hd, hd]
    exact f.inc a hp
  · intro _ p
    rw [← e.rk_app, hd, f.rk_sp]
  · intro Y X p
    exact e.injective (by rw [hd, f.sp_cyl, e.app_cyl, hd])

end OAI.NumberTheory.Langlands.WireSys.Spec
