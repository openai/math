module

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Wheel
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Permit

/-!
# Manufacturing wheels in synchrony
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


namespace Forge

open Supply Filter
variable {I : Type} {M : Machine I}

/-- Revision colors for all years. -/
abbrev Dyes (M : Machine I) (R : M.Revision) :=
  ∀ i, Dye (M.R i) (R i)

/-- Horizontal pasting palette. -/
abbrev pastels (M : Machine I) (R : M.Revision) : Dyes M R :=
  fun i => pasteDye (M.R i) (R i)

variable {D ι D' ι' : Type} [AddCommGroup D] [AddCommGroup D']
  {R : M.Revision} {e : Edict M D ι} {e' : Edict (M.revise R) D' ι'}
  {P : I → LoomPlan} {f : Dyes M R}

/-- Field a spoke for any sufficiently slow refinement, also licensing its
repainted mate at a destination. -/
theorem pair_slow {p : Forge M} {q : p.Revision R} {θ θ'}
    (plan : LoomPlan.Sound P e.st e.roles)
    (stock : p.Stocks e.st e.guard)
    (back : p.Backs θ e) (back' : (p.revise q).Backs θ' e')
    (h : p.Paints e.toWharf e'.toWharf f q) (t) :
    Slow e.st.U fun k =>
      let x := p.pack P t e.st.F e.guard k
      p.Deploy θ e x ∧
      (p.revise q).Deploy θ' e' (fun i => (x i).dye (f i)) := by
  have u := footprint_reserve plan p t
  have v : Reserve e'.st (p.footprint P t e.st.F) := by
    unfold Reserve
    rw [← h.filter]
    exact u.enlarge h.kit h.face (.of_forall fun _ => Set.Subset.rfl)
  have s := back'.licenses v
  rw [← h.filter] at s
  exact ((deploy_slow plan stock back t).and s).mono fun k _ ⟨a,b⟩ =>
    ⟨a,h.ready a.toReady,back'.axis,b⟩

variable {σ : Type} {p : σ → Forge M}
  {θ : σ → ℚ →+ Entry I D}

abbrev Revisions (p : σ → Forge M) (R : M.Revision) :=
  ∀ a, (p a).Revision R

@[instance_reducible]
def redo (p : σ → Forge M) (q : Revisions p R) : σ → Forge (M.revise R) :=
  fun a => (p a).revise (q a)

/-- Wheel material provider. -/
structure Factory (p : σ → Forge M) (e : Edict M D ι) (θ : σ → ℚ →+ Entry I D) : Prop where
  stocks (a) : (p a).Stocks e.st e.guard
  backs (a) : (p a).Backs (θ a) e

/-- Explicit wheel from a loom plan. -/
def make (p : σ → Forge M) (w : Wharf M)
    (P : I → LoomPlan) (t : σ → ℕ) (k : σ → I → ℕ) : Wheel p :=
  fun a => (p a).pack P (t a) w.st.F w.guard (k a)

variable {t : σ → ℕ}

theorem ok_make {k} (plan : LoomPlan.Sound P e.st e.roles)
    (ht : Function.Injective t)
    (g : ∀ a, (p a).Deploy (θ a) e ((p a).pack P (t a) e.st.F e.guard (k a))) :
    (make p e.toWharf P t k).Ok e θ :=
  ⟨g,fun _ _ ne => plan.inj.mono fun i h =>
    (P i).disjoint_foot h (ht.ne ne) _ _ _ _⟩

theorem Factory.make (h : Factory p e θ)
    (plan : LoomPlan.Sound P e.st e.roles) (ht : Function.Injective t) :
    ∃ k, (Forge.make p e.toWharf P t k).Ok e θ := by
  choose k _ g using fun a => (deploy_slow plan (h.stocks a) (h.backs a) (t a)).exists
  exact ⟨k,ok_make plan ht g⟩

variable {q : Revisions p R} {θ' : σ → ℚ →+ Entry I D'}

theorem Factory.make_pair (h : Factory p e θ)
    (plan : LoomPlan.Sound P e.st e.roles) (ht : Function.Injective t)
    (back : ∀ a, (redo p q a).Backs (θ' a) e')
    (paint : ∀ a, (p a).Paints e.toWharf e'.toWharf f (q a)) :
    ∃ k, let x := Forge.make p e.toWharf P t k
         x.Ok e θ ∧ (x.dye f q).Ok e' θ' := by
  choose k _ g using fun a =>
    (pair_slow plan (h.stocks a) (h.backs a) (back a) (paint a) (t a)).exists
  have z := ok_make plan ht fun a => (g a).1
  refine ⟨k,z,fun a => (g a).2,?_⟩
  intro a b ne
  rw [← (paint a).filter]
  exact z.disj ne

theorem fresh_plan {w : Wharf M} {W} (b : w.Basic) (u : Reserve w.st W) :
    ∃ P, LoomPlan.Sound P w.st w.roles ∧
      ∀ᶠ i in w.st.U.f, ∀ t f, Disjoint (W i) ((P i).foot t w.st.F f) := by
  obtain ⟨l,g,h⟩ := b.stock.has_heading
  obtain ⟨j,y,_,s⟩ := b.roles.after g u.spare.roleSpare
    ((h.and u.valid).mono fun _ a t ht => a.1.le _ (a.2 ht))
  refine ⟨_,LoomPlan.hireFrom_sound g (h.mono fun _ h => h.has) b.roles y,?_⟩
  filter_upwards [s,b.roles.hiring] with i s a t f
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  have lt := s x hx
  rw [Blueprint.role_reserve hx'] at lt
  exact (not_lt.mpr (((a (j i)).2 t).2)) lt

/-- Generate one fresh deployed spoke. -/
theorem fresh_box {p : Forge M} {θ W} (b : e.Basic) (u : Reserve e.st W)
    (stock : p.Stocks e.st e.guard) (back : p.Backs θ e) :
    ∃ x, p.Deploy θ e x ∧ ∀ᶠ i in e.st.U.f, Disjoint (W i) (x.foot i) := by
  obtain ⟨P,plan,f⟩ := fresh_plan b.toBasic u
  obtain ⟨k,_,a⟩ := (deploy_slow plan stock back 0).exists
  exact ⟨_,a,f.mono fun _ h => h _ _⟩

section
variable [Countable σ]

theorem Factory.wheel (h : Factory p e θ) (b : e.Basic) :
    ∃ x : Wheel p, x.Ok e θ := by
  obtain ⟨_,plan,_⟩ := fresh_plan b.toBasic Usage.empty
  obtain ⟨_,ht⟩ := Countable.exists_injective_nat σ
  obtain ⟨_,v⟩ := h.make plan ht
  exact ⟨_,v⟩

theorem Factory.pair (h : Factory p e θ) (b : e.Basic)
    (back : ∀ a, (redo p q a).Backs (θ' a) e')
    (paint : ∀ a, (p a).Paints e.toWharf e'.toWharf f (q a)) :
    ∃ x : Wheel p, x.Ok e θ ∧ (x.dye f q).Ok e' θ' := by
  obtain ⟨_,plan,_⟩ := fresh_plan b.toBasic Usage.empty
  obtain ⟨_,ht⟩ := Countable.exists_injective_nat σ
  obtain ⟨_,v⟩ := h.make_pair plan ht back paint
  exact ⟨_,v⟩

end

section
variable {p : Forge M}

theorem Ready.whole {s : Station I} {g r} {x : p.Box} (a : p.Ready s g r x) :
    ∀ᶠ i in s.U.f, x.grid.whole i ⊆ x.foot i := by
  filter_upwards [a.loaded] with i h
  exact Finset.union_subset (Finset.biUnion_subset.mpr fun j _ => (h.chip j).inside) h.anchor

end

theorem Factory.fresh [Finite σ] (h : Factory p e θ) (b : e.Basic)
    {W} (u : Reserve e.st W) :
    ∃ x : Wheel p, x.Ok e θ ∧ ∀ᶠ i in e.st.U.f, Disjoint (W i) (x.atlas.whole i) := by
  let := Fintype.ofFinite σ
  obtain ⟨_,plan,fresh⟩ := fresh_plan b.toBasic u
  obtain ⟨_,ht⟩ := Countable.exists_injective_nat σ
  obtain ⟨_,v⟩ := h.make plan ht
  refine ⟨_,v,?_⟩
  filter_upwards [fresh,eventually_all.mpr fun a => (v.deploy a).toReady.whole] with i f a
  apply Finset.disjoint_union_right.mpr
  refine ⟨?_, Finset.disjoint_left.mpr fun t ht hm => ?_⟩
  · change Disjoint _ ((Batch.unit _).use _)
    simp
  · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hm
    exact Finset.disjoint_left.mp (f _ _) ht (a j hj)

theorem Axis.coordinates {p : Forge M} {s : Station I} {θ : ℚ →+ Entry I D}
    (a : p.Axis s θ) (t : ℚ) :
    (θ t).width = t • p.x ∧ (θ t).year = fun _ => t • p.x := by
  let f : ℚ →+ Qty := ⟨⟨fun t => (θ t).width, by rw [map_zero];rfl⟩,
    fun x y => by change (θ _).width = _; rw [map_add]; rfl⟩
  constructor
  · change f t = _
    calc
      _ = f (t • (1:ℚ)) := by rw [smul_eq_mul, mul_one]
      _ = _ := by rw [map_rat_smul];exact congrArg (t • ·) a.width
  · funext i
    let g : ℚ →+ Qty := ⟨⟨fun t => (θ t).year i, by rw [map_zero];rfl⟩,
      fun x y => by change (θ _).year i = _; rw [map_add]; rfl⟩
    change g t = _
    calc
      _ = g (t • (1:ℚ)) := by rw [smul_eq_mul, mul_one]
      _ = _ := by rw [map_rat_smul];exact congrArg (t • ·) (congrFun a.year i)

theorem Axis.gridFee {p : Forge M} {θ} (a : p.Axis e.st θ) : e.GridFee θ := by
  intro t
  rw [(a.coordinates t).1, (a.coordinates t).2]
  exact .const fun c h => by rw [Pi.smul_apply, a.supports c h, smul_zero]

/-- Every positive direction constructible. -/
def Resourced (e : Edict M D ι) (d : ℕ) :=
  ∀ z, e.head.cone.Pos (Lab.qr z) →
    ∃ (p : Forge M) (θ : ℚ →+ Entry I D), p.n ≤ d ∧ e.head.lab (θ 1) = z ∧
      p.Stocks e.st e.guard ∧ p.Backs θ e

theorem Resourced.gridRenew [WheelLaw] {d} (h : Resourced e d) (b : e.Basic) :
    e.GridRenew d := by
  intro z pos r r0 W u
  obtain ⟨p,θ,n,lab,stock,back⟩ := h z pos
  obtain ⟨x,x0,f⟩ := fresh_box b (W := W)
    { u with roles := .of_forall fun _ _ _ => trivial } stock back
  refine ⟨_,_,_,n,lab,back.axis.gridFee,
    WheelLaw.spoke b x0 (r0.mono fun _ a => a.1),?_⟩
  filter_upwards [f,x0.toReady.whole] with i f y using Disjoint.mono_right y f

end Forge
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
