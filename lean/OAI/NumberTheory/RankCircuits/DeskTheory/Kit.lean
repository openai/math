module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Run
public import OAI.NumberTheory.RankCircuits.DeskTheory.Fresh

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Flow (Test Read Ctx Request)

/-- Free copies at cold. -/
def Reel.ray [Finite Ω] [Nonempty Ω] (x : Reel C Ω α) (p : S.Site) : Prop :=
  x.price .cold (record p id) = 0

@[reducible] def flavor : Option (FinPlace K) → Flavor K
  | none => .cold
  | some v => .fin v

omit [NumberField K] in
lemma flavor_na (v : Option (FinPlace K)) : (flavor v).NA := by cases v <;> constructor

/-- Data we will need to choose for probes. -/
structure Kit (C : Costs S K) where
  lab (v : Option (FinPlace K)) : Lab C (flavor v) (ports S v)
  world {α : Type} (x : Station C α) (v : FinPlace K) : Spectrum.World S v.1 α

namespace Kit

def setup (k : Kit C) : Setup K S where
  carrier := Station C
  finite := Station.finite
  nonempty := Station.nonempty
  liquid x t := x.ready.liquid (fun w => manifest S K (t w))
  cost v _ _ _ x _ e s t := (k.lab v).pay
    ((Reel.pi fun i => (x i).reel.placeAt (s i)).rename e (.refl _)) t
  ray x := x.reel.ray
  world := k.world

abbrev flow (k : Kit C) := k.setup.flow

variable {k : Kit C}

abbrev st (x : Desk k.setup α) : Station C α := x
abbrev box (k : Kit C) (x : Station C α) : Desk k.setup α := x

lemma liquid_eq (x : Desk k.setup α) (t : Ticket K α) :
    x.liquid t = (st x).ready.liquid (fun w => manifest S K (t w)) := rfl

lemma ht_eq (x : Desk k.setup α) : x.ht = (st x).ready.ht := by
  rw [Desk.ht,liquid_eq]
  simp only [Pi.zero_apply, map_zero]
  exact (st x).ready.liquid_zero

variable (c : Ctx k.flow)

abbrev item (i : c.I) := st (c.desk i).2
abbrev labels := ∀ i, (item c i).Ω

def part (s : c.I → ℝ) (i : c.I) := (item c i).reel.placeAt (s i)

/-- Rigging a context. -/
def rig (s : c.I → ℝ) : Reel C (labels c) c.Ω :=
  (Reel.pi (part c s)).rename c.symbols (.refl _)

lemma Q_eq (v) (s) (t) : c.Q v s t = (k.lab v).pay (rig c s) t := rfl

lemma parts_run (s) (i) : (part c s i).Run :=
  (item c i).ready.run_start (s i)

lemma rig_iso (s) : (rig c s).Iso (Reel.pi (part c s)) c.symbols (.refl _) :=
  Reel.rename_iso ..

lemma rig_run (s) : (rig c s).Run :=
  (rig_iso c s).run (Reel.Run.pi (parts_run c s))

lemma rig_anchor {s} {h} (hh : ∀ i, h ≤ s i) : (rig c s).Anchor h :=
  (rig_iso c s).anchor (Reel.Anchor.pi (fun i => (item c i).ready.anchor_start (hh i)))

lemma rig_behind (s) : (rig c s).Behind :=
  (rig_iso c s).behind (Reel.Behind.pi (fun i => (item c i).ready.behind.placeAt _))

lemma rig_zero_iso :
    (rig c 0).Iso (Reel.pi (fun i => (item c i).reel)) c.symbols (.refl _) := by
  have eq : part c 0 = fun i => (item c i).reel := by funext i; simp [part]
  rw [← eq]
  exact rig_iso c _

lemma rig_ready : (rig c 0).Ready :=
  (rig_zero_iso c).ready (Reel.Ready.pi (fun i => (item c i).ready))

lemma rig_sym (s) (a) (i) :
    c.sym i ((rig c s).port a) = (item c i).reel.port (a i) :=
  congrFun ((rig_iso c s).comm a) i

lemma rig_port (s) (a) :
    c.symbols ((rig c s).port a) = fun i => (item c i).reel.port (a i) :=
  (rig_iso c s).comm a

lemma rig_shot (s) (t) :
    (rig c s).shot t =
      ∑ i, Shot.pull (proj i) (Shot.shift (s i) ((item c i).reel.shot t)) := by
  rw [(rig_iso c s).shot]
  change Shot.pull id _ = _
  rw [Shot.pull_id]
  rfl

lemma rig_cfg (s) (t) :
    ((rig c s).shot t).cfg = ∑ i,
      pull (proj i) (shift (s i) ((item c i).reel.shot t).cfg) := by
  simp [rig_shot, Shot.cfg_sum]

lemma rig_start (s) (i) {t : Clock} (ht : 0 ≤ t) :
    ((rig c s).shot t).cfg.Holds (S.core (s i)) (c.sym i ∘ (rig c s).port) := by
  rw [rig_cfg]
  apply holds_sum (Finset.mem_univ i)
  have eq : c.sym i ∘ (rig c s).port = (item c i).reel.port ∘ proj i :=
    funext (fun a => rig_sym c s a i)
  rw [eq]
  apply Holds.pull
  rw [← zero_add (s i), ← Scene.shift_core]
  simpa using ((item c i).ready.ported ht).shift (s i)

lemma rig_base (s) (v : Flavor K) :
    (rig c s).price v 0 = ∑ i, (item c i).reel.price v 0 := by
  have r := fun i => (parts_run c s i).toRoll
  have h := (rig_iso c s).price (Reel.Roll.pi r) v good_zero
  rw [map_zero] at h
  rw [h,Reel.base_pi r]
  exact Finset.sum_congr rfl (fun i _ => (item c i).ready.roll.placeAt_base _ v)

lemma Q_exact (v) (s) (d : ℝ) (f : c.Ω → α) :
    c.Q v s (.exact d f) = (rig c s).up (flavor v) (send d f) := by
  rw [Q_eq,Lab.pay_exact _ (rig_run c s)]

lemma Q_cold (s) (t : Exact c.Ω) :
    c.Q none s t = (rig c s).price .cold (manifest S K t) := by
  rw [Q_eq, (k.lab none).pay_plain (rig_run c s) (plain_tape t)]
  exact (rig_run c s).toRoll.up_cold _

lemma Q_widen (v) (s) (t : Exact c.Ω) :
    c.Q v s (widen t) = (rig c s).up (flavor v) (manifest S K t) := by
  rw [Q_eq, (k.lab v).pay_plain (rig_run c s) (widen_tape t),widen_manifest]

lemma ent_eq (f : c.Ω → α) : c.ent f = (rig c 0).H f := by
  rw [Flow.Ctx.ent,Q_exact]
  exact (rig_run c 0).toRoll.up_cold _

variable (x : Desk k.setup α)

def oneLabel : labels x.ctx ≃ (st x).Ω where
  toFun a := a ()
  invFun b _ := b
  left_inv _ := rfl
  right_inv _ := rfl

lemma single_iso_start (s) :
    (rig x.ctx s).Iso ((st x).reel.placeAt (s ())) (.refl _) (oneLabel x) where
  shot t := by
    rw [rig_shot]
    change ∑ i : Unit, _ = _
    rw [Fintype.sum_unique]
    rfl
  port := funext (fun a => rig_sym x.ctx s a ())

lemma single_iso :
    (rig x.ctx 0).Iso (st x).reel (.refl _) (oneLabel x) := by
  simpa using single_iso_start x 0

lemma Q_single (v) (t) :
    x.ctx.Q v 0 t = (k.lab v).pay (st x).reel t := by
  rw [Q_eq]
  exact Lab.pay_iso_same _ (single_iso x) (st x).ready.run _

lemma Q_single_exact (v) (d : ℝ) (f : α → β) :
    x.ctx.Q v 0 (.exact d f) = (st x).reel.up (flavor v) (send d f) := by
  rw [Q_single]
  exact Lab.pay_exact _ (st x).ready.run _ _

lemma Q_single_cold (t : Exact α) :
    x.ctx.Q none 0 t = (st x).reel.price .cold (manifest S K t) := by
  rw [Q_single, (k.lab none).pay_plain (st x).ready.run (plain_tape t)]
  exact (st x).ready.roll.up_cold _

lemma H_eq (f : α → β) : x.H f = (st x).reel.H f := by
  rw [Desk.H,Flow.Ctx.ent,Q_single_exact]
  exact (st x).ready.roll.up_cold _

lemma e_eq : x.e = (st x).reel.e := H_eq x id

lemma flow_e (i : c.I) :
    k.flow.e (c.desk i) = (item c i).reel.e :=
  e_eq (c.desk i).2

end Kit

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
