module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Stable
public import OAI.NumberTheory.RankCircuits.DeskTheory.Translator
public import OAI.NumberTheory.RankCircuits.DeskTheory.Run
public import OAI.NumberTheory.RankCircuits.DeskTheory.Cap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

open Flow (Test Read Ctx)
open Translator

structure Panel (S : Scene) (K : Type) [Field K] (Ω α : Type) where
  base : Clock → Config S K Ω
  a : Ω → α
  h : ℝ

namespace Panel

section

variable (p : Panel S K Ω α) (t : Test (Hot S v) α)

def run (r : Clock) : Session S v Ω :=
  (wick p.h).run (stage (p.base r) p.a t) (Tape.pull p.a (tape t))

def Valid := ∀ᶠ r in horizon, Plug p.h (p.base r) p.a

def Prices [Finite Ω] [Nonempty Ω] (R : Arena C v.2) (Q : Test (Hot S v) α → ℝ) : Prop :=
  ∀ t u : Test (Hot S v) α,
    Tendsto (fun r => (p.run t r).cost R - (p.run u r).cost R) horizon (𝓝 (Q t - Q u))

omit [NumberField K]

lemma run_light (g : Light p.base) : Light (p.run t) :=
  g.map fun b => (wick p.h).run (stage b p.a t) (Tape.pull p.a (tape t))

lemma run_zero (r : Clock) : p.run (v := v) 0 r = ⟨p.base r,0⟩ := by
  simp [run,Translator.run]

lemma run_exact (d : ℝ) (f : α → β) (r : Clock) :
    p.run (t + Test.exact d f) r = (p.run t r).put (send d (f ∘ p.a)) := by
  simp [run,Translator.run,stage_add,stage_exact,Session.put]

def dial (p : Panel S K Ω α) (v : FinPlace K) (l : WLabel S) (d : ℝ) :=
  (wick (v := v) p.h).dial l d

lemma ready (p : Panel S K Ω α) (v : FinPlace K) (l : WLabel S) (d : ℝ) :
    l.Ready v.1 (p.dial v l d) 0 (d-p.h) :=
  (l.eventually_ready _ _ _).exists.choose_spec

lemma run_probe (d : ℝ) (l : WLabel S) (f : α → Ainf v.1) (r : Clock) :
    p.run (t + Test.probe d l f) r =
      (p.run t r).ask (l.compile (f ∘ p.a) (p.dial v l d) p.h 0 (d-p.h)) := by
  simp only [run,Translator.run,stage_add,stage_probe,map_add,tape_probe,
    Tape.pull_read]
  rw [Translator.read]
  rfl

lemma sub (u) (r : Clock) : (p.run t r).Sub (p.run (t+u) r) := by
  rw [run,run,stage_add,map_add,map_add]
  simp only [Session.Sub, Translator.run, map_add]
  exact ⟨⟨_,rfl⟩,_,rfl⟩

variable {p}

lemma Valid.open (g : p.Valid) : ∀ᶠ r in horizon, (p.run t r).Open p.h p.a := by
  filter_upwards [g] with r u
  exact ⟨(wick p.h).valid ((u.stage t).legit _), (u.stage t).port⟩

lemma Valid.spectator (g : p.Valid) (u) : Sees.Spectator (p.run t) (p.run (t+u)) :=
  (g.open (t+u)).mono fun r h => ⟨p.sub t u r,h.valid⟩

end

lemma shell_eq (p : Nat.Primes) (F : Frame S) (b : Band)
    (e : b.a * p.val = b.b) (n : ℕ) :
    WLabel.shell p F b.a b.pos n = bandLabel F b n := by
  rcases b with ⟨a,b,h,g⟩
  have : (p.val:ℝ)*a = b := (mul_comm _ _).trans e
  subst b
  rfl

variable [Finite Ω] [Nonempty Ω] [World.Rules S v.1]
variable {P : Setup K S} [Flow.Laws P.flow] {c : Ctx P.flow}
variable {s : c.I → ℝ} {t : Test (Hot S v) c.Ω}
variable {p : Panel S K Ω c.Ω} {w : World S v.1 c.Ω} {R : Arena C v.2}

lemma Prices.digit_cap (q : p.Prices R (c.Q (some v) s)) (g : p.Valid)
    (sw : Sees R (p.run t) p.h p.a w) (fw : w.Forward)
    (d : ℝ) (F : Frame S) (b : Band) (n : ℕ) (f : c.Ω → ℤ)
    (e : b.a * v.1.val = b.b) (le : p.h ≤ d)
    (hit : w.Hit (bandLabel F b n) 0 (d-p.h) (fun i => (f i : Ainf v.1))) :
    Cap c (some v) s t (Test.exact d (fun i => (f i : ZMod (v.1.val^n)))) 0 := by
  rw [← shell_eq v.1 F b e] at hit
  have digit := World.Rules.digit fw f b.pos n F (sub_nonneg.mpr le) hit
  apply Cap.via_bits
  intro z u
  let bit := z ∘ (fun i => (f i : ZMod (v.1.val^n)))
  rw [← sub_le_iff_le_add']
  refine sw.bit_le (g.spectator t u) F le bit (digit bit ?_) ?_
  · intro i j h
    exact congrArg z ((ZMod.intCast_eq_intCast_iff ..).mpr (by rwa [Nat.cast_pow]))
  · refine (q (t+u+Test.exact d bit) (t+u)).congr' (Eventually.of_forall fun r => ?_)
    rw [p.run_exact (t+u) d bit r]

lemma Prices.sound (q : p.Prices R (c.Q (some v) s)) (g : p.Valid)
    (sw : Sees R (p.run t) p.h p.a w) (fw : w.Forward)
    (carry : ∀ i, ((c.desk i).2.world v).Carries id w (c.sym i))
    (starts : ∀ i, ∀ᶠ r in horizon, (p.base r).Holds (S.core (s i)) (c.sym i ∘ p.a)) :
    Sound c v s t p.h w where
  forward := fw
  carry := carry
  exact := by
    intro d A f hf k l
    have ev : ∀ᶠ r in horizon, (p.run t r).c.Holds (S.core d) (f ∘ p.a) := by
      rcases Test.mem_add.mp hf with h|h
      · exact Eventually.of_forall fun _ => stage_holds h
      · obtain ⟨i,-,e⟩ := Test.mem_sum.mp h
        cases Test.mem_exact.mp e
        exact (starts i).mono fun _ u => u.add
    exact sw.exact (ev.mono fun _ u => u.comp k)
  probe := by
    intro d l f hf
    apply sw.to_hit
    filter_upwards [g] with r plug
    exact (wick p.h).installed R (wick_ready _ _) ((plug.stage t).legit _)
      (Lab.tape_has p.a hf)
  add_probe := by
    intro u d l f b c m hm sl low high
    rw [← sub_le_iff_le_add']
    refine sw.scan_le (g.spectator t u) (p.ready v l d) sl hm low high ?_
    refine (q (t+u+Test.probe d l f) (t+u)).congr' (Eventually.of_forall fun r => ?_)
    rw [p.run_probe (t+u) d l f r]
  add_digit := by
    intro u d F b n f e le hit
    simpa only [add_zero] using q.digit_cap g sw fw d F b n f e le hit u

end Panel

namespace Reel

variable [Finite Ω] [Nonempty Ω]
variable {x : Reel C Ω α} {h : ℝ}

lemma prices [World.Rules S v.1] (R : Arena C v.2) (hx : x.Run)
    (a : x.Anchor h) {base : Clock → Config S K Ω}
    (g : Panel.Valid ⟨base,x.port,h⟩)
    (m : ∀ᶠ r in horizon, Match (base r) ((x.shot r).cfg + send h x.port)) :
    Panel.Prices ⟨base,x.port,h⟩ R ((hotLab R).pay x) := by
  intro t u
  rw [(hotLab R).pay_eq hx a t, (hotLab R).pay_eq hx a u, sub_sub_sub_cancel_right]
  refine (((hotLab R).tendsto_mount hx.toRoll h t).sub
    ((hotLab R).tendsto_mount hx.toRoll h u)).congr' ?_
  filter_upwards [g,m,eventually_ge 0] with r plug i hr
  rw [(hotLab R).raw_eq_meter plug i (hx.valid hr) t,
    (hotLab R).raw_eq_meter plug i (hx.valid hr) u,
    sub_sub_sub_cancel_right]
  rfl

def panel (x : Reel C Ω α) (h : ℝ) : Panel S K Ω α :=
  ⟨fun r => (x.shot r).cfg + send h x.port, x.port, h⟩

lemma Pulse.panel (hx : x.Pulse) (h) : (x.panel h).Valid :=
  (eventually_ge 0).mono fun _ hr => Lab.mount_plug (hx.valid hr) _ _

lemma Pulse.panel_light (hx : x.Pulse) (h) : Light (x.panel h).base :=
  hx.light.map fun z => z.cfg + send h x.port

omit [Finite Ω] [Nonempty Ω] in
lemma panel_run_add (x : Reel C Ω α) (h) (t : Test (Hot S v) α) (r) :
    ∃ d, ((x.panel h).run t r).c = (x.shot r).cfg + d :=
  ⟨_, add_assoc ..⟩

lemma Run.panel_prices [World.Rules S v.1] (R : Arena C v.2)
    (hx : x.Run) (a : x.Anchor h) :
    (x.panel h).Prices R ((hotLab R).pay x) :=
  prices R hx a (hx.panel _) (Eventually.of_forall fun _ => Match.refl _)

def console (x : Reel C Ω α) : Panel S K Ω α :=
  ⟨fun r => (x.shot r).cfg, x.port, 0⟩

lemma Ready.console (hx : x.Ready) : x.console.Valid :=
  (eventually_ge 0).mono fun _ hr => ⟨hx.valid hr,hx.ported hr⟩

lemma Ready.console_prices [World.Rules S v.1] (R : Arena C v.2)
    (hx : x.Ready) :
    x.console.Prices R ((hotLab R).pay x) :=
  prices R hx.run (hx.anchor le_rfl) hx.console
    ((eventually_ge 0).mono fun _ hr => (RD.holds (hx.ported hr)).cert)

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
