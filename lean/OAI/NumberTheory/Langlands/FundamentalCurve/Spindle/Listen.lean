module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Console
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrongCuts

/-!
# Horizontal cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Arith Filter Topology


open scoped Ac

namespace Relay

open RelA

variable {R S : Arith} {W : Ac} [Tensor W] {F : TFun W R.B} {G : TFun W S.B}
  {X : W} (m : BasedTMap F G) (a : Station F X)

theorem pull_send (p : a.B.Cut) :
    (send m a).tag.pull (m.g.sub p) = m.cut (a.tag.pull p) := by
  change ((m.giso X).inv.asRel ≫ᵣ m.g.relMap a.tag).pull _ =
    (m.giso X).hom.push _
  rw [seq_pull, ← m.exactG.sub_rel_pull, asRel_pull, IsoA.push_eq_pull]

theorem push_send (p : Sb (f F X)) :
    (send m a).tag.push (m.cut p) = m.g.sub (a.tag.push p) := by
  change ((m.giso X).inv.asRel ≫ᵣ m.g.relMap a.tag).push ((m.giso X).hom.push _) = _
  rw [seq_push, asRel_push, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push,
    m.exactG.sub_rel_push]

end Relay

open scoped Ac

variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor]
  [Serre.Available.{0}] {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
  {X Y : Clear U R}

namespace Console

open Port

variable (c : Console U D)
variable {a : Port D X} {b : Port D Y}

abbrev Feed (a : Port D X) := ∀ i, (a.y i).Cut

def glow (p : Feed a) : (a.rope c.v).Cuts :=
  fun i => (air D).g.sub (p i)

abbrev readout (p : Feed a) := (a.rope c.v).cut (c.glow p)
abbrev signal (p : Feed a) := (a.rope c.v).value (c.glow p)
abbrev Wins (p : Feed a) := (a.rope c.v).Wins (c.glow p)

def listen (a : Port D X) (i : I) (p : (a.y i).Cut) :=
  (res D).ofCut (X := X.rep i) ((a.tag i).pull p)

theorem readout_eq (p : Feed a) :
    c.readout p = (rawPlan U R).sub (amber U R X)
      (fun i => D.sub.incl (listen a i (p i))) := by
  unfold readout Rope.cut
  refine congrArg _ (funext fun i => ?_)
  refine (Relay.pull_send (air D) (a.station i) (p i)).trans ?_
  refine Eq.trans ?_ (c.good.realize_cut (listen a i (p i)))
  rw [listen, c.good.full.cut_ofCut]; rfl

theorem plain (p : Feed a) : Plain D (c.readout p) :=
  ⟨_, (c.readout_eq p).symm⟩

theorem of_plain (h : a.Valid) {K} (hk : Plain D K) :
    ∃ p : Feed a, c.readout p = K := by
  obtain ⟨s,rfl⟩ := hk
  let p : Feed a := fun i => (a.tag i).push ((res D).cut (s i))
  have e : c.glow p = (fun i => ((a.rope c.v).tag i).push (D.sub.incl (s i))) := by
    funext i
    have t := Relay.push_send (air D) (a.station i) ((res D).cut (s i))
    erw [c.good.realize_cut (s i)] at t
    exact t.symm
  refine ⟨p, ?_⟩
  rw [readout, e]
  exact (h.calm c.v).stable.cut_tag _

def tone (a : Port D X) (i : I) (p : (a.y i).Cut) : EReal := (a.y i).d p + ↑(a.c i * rk p)


include c in
theorem score_tone (a : Port D X) (i : I) (p : (a.y i).Cut) :
    a.score i ((air D).g.sub p) = tone a i p := by
  have := c.good.coherent
  have := c.coherent
  change (a.paint i).d ((res D).realize.g.sub p) +
    ↑(a.c i * rk ((res D).realize.g.sub p)) = _
  erw [c.good.strong.d, (res D).realize.rk_g_sub]
  rfl

theorem glow_d (p : Feed a) (i : I) :
    ((a.rope c.v).B i).d (c.glow p i) = tone a i (p i) :=
  (a.rope_score ..).trans (c.score_tone ..)

theorem tendsto_signal (p : Feed a) :
    Tendsto (fun i => tone a i (p i)) U.f (𝓝 (c.signal p)) :=
  ((a.rope c.v).tendsto_value (c.glow p)).congr (c.glow_d p)

theorem signal_le (p : Feed a) : c.signal p ≤ a.d (c.readout p) := by
  rw [← rope_d a c.v]; exact Rope.value_le ..

theorem glow_rk (p : Feed a) (i : I) : rk (c.glow p i) = rk (p i) :=
  (res D).realize.rk_g_sub _

theorem readout_rk (h : a.Valid) (p : Feed a) :
    Tendsto (fun i => rk (p i)) U.f (𝓝 (rk (c.readout p))) :=
  ((h.calm c.v).stable.cut_rk (c.glow p)).congr (c.glow_rk p)

theorem glow_top :
    c.glow (a := a) (fun _ => ⊤) = fun _ => ⊤ :=
  funext fun _ => (air D).g.sub_top

theorem glow_bot :
    c.glow (a := a) (fun _ => ⊥) = fun _ => ⊥ :=
  funext fun _ => (air D).g.sub_bot

theorem glow_inf (p q : Feed a) :
    c.glow (a := a) (fun i => p i ⊓ q i) = fun i => c.glow p i ⊓ c.glow q i :=
  funext fun _ => (air D).exactG.sub_inf _ _

theorem glow_sup (p q : Feed a) :
    c.glow (a := a) (fun i => p i ⊔ q i) = fun i => c.glow p i ⊔ c.glow q i :=
  funext fun _ => (air D).exactG.sub_sup _ _

theorem wins_iff (p : Feed a) (K) :
    c.Wins p K ↔ c.readout p = K ∧ c.signal p = a.d K := by
  rw [← rope_d a c.v]
  exact ⟨fun h => ⟨h.eq,h.val⟩, fun h => ⟨h.1,h.2⟩⟩

include c in
theorem d_ne_top (h : a.Valid) (K) : a.d K ≠ ⊤ := by
  rw [← rope_d a c.v]; exact (h.calm c.v).d_ne_top c.l _

end Console

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
