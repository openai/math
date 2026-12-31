module

public import OAI.NumberTheory.Langlands.WireSys.WireBasic
public import OAI.NumberTheory.Langlands.RankUL

/-!
# Rank ultraproducts of wire systems

As with RankUL, represented by a quotient witness exposing structural properties
rather than internals. See also ULExist for existence and ULHom for functoriality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

open Filter Topology

variable {C : Ac} [Tensor C] {I : Type*}

/-- Exhibits T as rank ultraproduct. -/
structure UL (U : UFrame I) (S : I → WireSys C) (T : WireSys C)
    extends RankUL U (fun i => (S i).len) T.toRankPP where
  cls_cyl (Y : C) {X} (p : ∀ i, (S i).pred X) :
    cls (fun i => (S i).ten.cyl Y (p i)) = T.ten.cyl Y (cls p)

/-- Mass boundedness (along the ultrafilter, separately on each wire). -/
def Bdd (U : UFrame I) (S : I → WireSys C) : Prop :=
  ∀ X, ∃ c, ∀ᶠ i in U.f, (S i).mass X ≤ c

theorem bdd_const (U : UFrame I) (S : WireSys C) : Bdd U (fun _ => S) :=
  fun X => ⟨S.mass X, Eventually.of_forall fun _ => le_rfl⟩

namespace UL

variable {U : UFrame I} {S : I → WireSys C} {T : WireSys C}
variable (Q : UL U S T) {X Y : C}

attribute [simp] cls_cyl

@[simp] theorem cls_lcyl (Y : C) (p : ∀ i, (S i).pred X) :
    Q.cls (fun i => (S i).ten.lcyl Y (p i)) = T.ten.lcyl Y (Q.cls p) := by
  simp only [TensorPP.lcyl, RankUL.cls_map, cls_cyl]

@[simp] theorem cls_rect (p : ∀ i, (S i).pred X) (q : ∀ i, (S i).pred Y) :
    Q.cls (fun i => (S i).ten.rect (p i) (q i)) = T.ten.rect (Q.cls p) (Q.cls q) := by
  simp only [TensorPP.rect, RankUL.cls_inf, cls_cyl, cls_lcyl]

theorem tendsto_rk (p : ∀ i, (S i).pred X) :
    Tendsto (fun i => rk (p i)) U.f (𝓝 (rk (Q.cls p))) :=
  Q.tendsto_len p

include Q in
theorem tendsto_mass (X : C) : Tendsto (fun i => (S i).mass X) U.f (𝓝 (T.mass X)) := by
  simpa only [rk_top, Q.cls_top] using Q.tendsto_rk (X := X) (fun _ => ⊤)

include Q in
theorem bdd : Bdd U S :=
  fun X => ⟨_, (Q.tendsto_mass X).eventually (ge_mem_nhds (lt_add_one _))⟩

theorem tendsto_gap (p q : ∀ i, (S i).pred X) :
    Tendsto (fun i => gap (p i) (q i)) U.f (𝓝 (gap (Q.cls p) (Q.cls q))) :=
  Q.toRankUL.tendsto_gap p q

theorem tendsto_dist (p q : ∀ i, (S i).pred X) :
    Tendsto (fun i => dist (p i) (q i)) U.f (𝓝 (dist (Q.cls p) (Q.cls q))) := by
  simp only [RankPP.dist_eq]
  exact Q.toRankUL.tendsto_dist p q

theorem eq_iff {p q : ∀ i, (S i).pred X} :
    Q.cls p = Q.cls q ↔ Tendsto (fun i => dist (p i) (q i)) U.f (𝓝 0) := by
  simp only [RankPP.dist_eq]
  exact Q.toRankUL.eq_iff

theorem le_iff {p q : ∀ i, (S i).pred X} :
    Q.cls p ≤ Q.cls q ↔ Tendsto (fun i => gap (p i) (q i)) U.f (𝓝 0) :=
  Q.toRankUL.le_iff

include Q in
theorem independent_of_eventually (h : ∀ᶠ i in U.f, (S i).Independent) :
    T.Independent where
  rect x y := by
    obtain ⟨p, rfl⟩ := Q.surj x
    obtain ⟨q, rfl⟩ := Q.surj y
    rw [← Q.cls_rect]
    refine tendsto_nhds_unique (Q.tendsto_rk _) ?_
    apply ((Q.tendsto_rk p).mul (Q.tendsto_rk q)).congr'
    exact h.mono fun i _ => ((S i).rk_rect (p i) (q i)).symm

include Q in
theorem independent [∀ i, (S i).Independent] : T.Independent :=
  Q.independent_of_eventually (Eventually.of_forall fun _ => inferInstance)

end UL
end OAI.NumberTheory.Langlands.WireSys
