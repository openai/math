module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Estate
public import OAI.NumberTheory.RankCircuits.DeskTheory.Panel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

open Flow (Test Ctx)

section
variable {P : Setup K S} [Flow.Laws P.flow]

lemma Q_injective (x : Desk P α) (v) {d : ℝ} (hd : 0 ≤ d)
    {f : α → β} (inj : Function.Injective f) :
    x.ctx.Q v 0 (.exact d f) = d * x.e := by
  change _ = d * x.ctx.ent id
  rw [x.ctx.ent_inj Function.injective_id,Finset.mul_sum,
    x.ctx.Q_exact_inj v 0 (fun _ => hd) inj]
  simp

lemma quiet_of_sound [World.Rules S v.1] (x : Desk P α)
    (s : Sound x.ctx v 0 0 0 (x.world v)) (q : (x.world v).Quiet id) :
    x.e = 0 := by
  have := x.finite
  let := Fintype.ofFinite α
  let n := Fintype.card α
  let σ : α ≃ Fin n := Fintype.equivFin α
  let f : α → ℤ := fun i => (σ i).val
  have inj : Function.Injective (fun i => (f i : ZMod (v.1.val^n))) := by
    have val (i) : (f i : ZMod (v.1.val^n)).val = (σ i).val := by
      rw [show (f i : ZMod (v.1.val^n)) = ((σ i).val : ℕ) by simp [f]]
      exact ZMod.val_natCast_of_lt ((σ i).isLt.trans (Nat.lt_pow_self v.1.property.one_lt))
    intro i j e
    exact σ.injective (Fin.ext (by rw [← val, ← val]; exact congrArg ZMod.val e))
  let F := Classical.ofNonempty (α := Frame S)
  let b : Band := ⟨1,v.1.val,one_pos,by exact_mod_cast v.1.property.one_lt⟩
  obtain ⟨d,hd,h⟩ := World.Rules.quiet_hit (fun i => (f i : Ainf v.1))
    (bandLabel F b n) (q (fun i => (f i : Ainf v.1)) n)
  have cost := s.add_digit 0 d F b n f (one_mul _) hd.le (by rw [sub_zero]; exact h)
  rw [add_zero, zero_add, Flow.Ctx.Q_zero,Q_injective x _ hd.le inj] at cost
  exact le_antisymm (nonpos_of_mul_nonpos_right cost hd) x.e_nonneg

end

open Kit

namespace Estate

variable [WAPI] {k : Kit C} (E : Estate k)
include E

lemma single (d : Desk k.setup α) (v : FinPlace K) :
    Sound d.ctx v 0 0 0 (d.world v) := by
  let : Flow.Laws k.setup.flow := k.flow_laws
  let p := (st d).reel.console
  have q : p.Prices (E.arena v) (d.ctx.Q (some v) 0) := by
    rw [funext (Q_single d (some v)), E.lab v]
    exact (st d).ready.console_prices (E.arena v)
  apply q.sound (c := d.ctx) (p := p) (st d).ready.console _ (E.forward d v)
  · exact fun _ => World.Carries.refl _ id
  · intro i
    exact (eventually_ge 0).mono fun _ hr => (st d).ready.ported hr
  · have e : p.run (v := v) 0 = (st d).reel.bare := funext p.run_zero
    rw [e]
    exact E.see d v

lemma sound (c : Ctx k.setup.flow) (v : FinPlace K) (s) (t) (h)
    (hh : ∀ i, h ≤ s i) :
    ∃ w, Sound c v s t h w := by
  let : Flow.Laws k.setup.flow := k.flow_laws
  let x := rig c s
  have run := rig_run c s
  let p := x.panel h
  have g : p.Valid := run.panel h
  have q : p.Prices (E.arena v) (c.Q (some v) s) := by
    rw [funext (Q_eq c (some v) s), E.lab v]
    exact run.panel_prices (E.arena v) (rig_anchor c hh)
  obtain ⟨w,sw⟩ := Sees.exists_world (E.arena v)
    (p.run_light t (run.panel_light h)) (g.open t)
  have add := Eventually.of_forall (f := horizon) (x.panel_run_add h t)
  refine ⟨w,q.sound g sw (sw.forward (rig_behind c s) add) ?_ ?_⟩
  · intro i
    exact (E.see (c.desk i).2 v).sees sw add (rig_inlet c s i)
  · intro i
    filter_upwards [eventually_ge 0] with r hr
    exact (rig_start c s i hr).add

theorem probing : Probing k.setup where
  single := E.single
  sound := E.sound
  quiet d v :=
    letI : Flow.Laws k.setup.flow := k.flow_laws
    quiet_of_sound d (E.single d v)
  cold := cold_limit
  scale := cold_scale

end Estate

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
