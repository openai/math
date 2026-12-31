module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Panel
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Uncage

/-!
# Uncaging a panel

We show how to apply the exact uncaging lemma for joint heating on
a panel. This gives a penalty estimate subject to a carry bound (handled
elsewhere).

For panel validity h and a fine catalyst a (ha), we have a gate
`packM` writing the message as catalyst and latent, reading the
message function modulo periods. Translating the catalyst component
by the outside catalyst letter gives our uncaging.

After uncaging, the noise n still enters: we have outer signal,
hot κ = k - n where k is inner noise coordinate of message,
and thermal on n and latent. The signal here is shifted by the carry
when adding κ and n. So if we are given a bound for removing this
carry, we get the desired target: hot κ means we can view the thermal
as being on k and latent instead. Hence the penalty estimate.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression
open EN Canvas Lab

variable {ι B : Type} [Fintype ι] [AddCommGroup B]
  {H : Geo finiteKit} {T : ℝ} {M : Lab finiteKit} {D : ALab finiteKit}
  {m : Msg ι B M} {J : Mark ι B D}
  {x : State H D.lab} {I : Type*}

namespace Panel

variable (p : Panel ι B M)

/-- Carry shift on the panel catalyst. n noise and κ hot. -/
def bump (σ : V ι) (n κ : p.b.Noise) : p.o.C :=
  p.o.q (p.b.node σ n + p.b.node σ κ - p.b.node σ (κ + n))

/-- The canvas carry estimate we'll need. -/
def CarryOK (σ : V ι) (T : ℝ) (z : State H p.o.C.lab) (r : ℝ) : Prop :=
  ∀ {I : Type} (c : I → p.o.C) (κ n : I → p.b.Noise) (u : I → p.U),
    let hot := tile κ (anchor H p.b.noise.lab T)
    let th := tile (fun i => (n i, u i)) (p.b.state H p.smooth T)
    Close r
      (tile (fun i => c i + p.bump σ (n i) (κ i)) z * hot * th)
      (tile c z * hot * th)

def gateFunction (i : p.b.noise.lab.prod M) : p.b.noise.lab.prod M :=
  (p.k i.2 - i.1, i.2)

/-- Replace n with κ. -/
def wrap : Gate (p.b.noise.lab.prod M) (p.b.noise.lab.prod M) where
  toEquiv := (show Function.Involutive p.gateFunction by intro i;simp [gateFunction]).toPerm _
  isMap' := trivial

namespace Valid
variable {p} (h : p.Valid m J) {a : Catalyst ι B} (ha : p.Blessed m J a)

def tilt (b : a.C) : Gate M M :=
  (h.packM ha).trans
    (((show Gate a.C.lab a.C.lab from ⟨Equiv.addLeft b, trivial⟩).prod (.refl _)).trans
      (h.packM ha).symm)

lemma tilt_spec (b : a.C) (v : M) :
    a.q (m.m (h.tilt ha b v)) = b + a.q (m.m v) ∧ p.u (h.tilt ha b v) = p.u v := by
  rw [←Prod.mk.injEq, ←packM_apply h ha, tilt, Gate.trans_apply,
    Gate.trans_apply, Gate.apply_symm_apply, h.packM_apply]
  rfl

abbrev NM (p : Panel ι B M) := p.b.noise.lab.prod M

def focus : Gate (NM p) (a.C.lab.prod (p.b.noise.lab.prod p.U)) :=
  ((Gate.refl _).prod (h.packM ha)).trans
    ⟨⟨fun (n, c, u) => (c + (p.stage a).nodeVal m.σ n, n, u),
      fun (c, n, u) => (n, c - (p.stage a).nodeVal m.σ n, u),
      fun (_, _, _) => by simp, fun (_, _, _) => by simp⟩, trivial⟩

def remainder (T : ℝ) (x : State H D.lab) : State H (NM p) :=
  push (h.focus ha).symm
    (a.signal J T x ⊗ₑ p.b.state H p.smooth T)

lemma tile_rem (n : I → p.b.Noise) (v : I → M) :
    tile (fun i => (n i, v i)) (h.remainder ha T x) =
      tile (fun i => a.q (m.m (v i)) + (p.stage a).nodeVal m.σ (n i)) (a.signal J T x) *
      tile (fun i => (n i, p.u (v i))) (p.b.state H p.smooth T) := by
  have he n v : h.focus ha (n, v) =
      (a.q (m.m v) + (p.stage a).nodeVal m.σ n, n, p.u v) := by
    change ((h.packM ha v).1 + _, n, (h.packM ha v).2)=_
    rw [h.packM_apply]
    rfl
  rw [remainder, tile_push, Gate.symm_symm]
  simp only [he]
  rfl


lemma tile_tilt (b : I → a.C) (n : I → p.b.Noise) (v : I → M) :
    tile (fun i => (n i, h.tilt ha (b i) (v i))) (h.remainder ha T x) =
      tile (fun i => b i + a.q (m.m (v i)) + (p.stage a).nodeVal m.σ (n i))
        (a.signal J T x) *
      tile (fun i => (n i, p.u (v i))) (p.b.state H p.smooth T) := by
  rw [tile_rem];simp only [h.tilt_spec]

lemma fills (b : I → a.C) (n : I → p.b.Noise) (v : I → M) :
    Fills (tile (fun i => ((b i, n i), v i)) ((p.stage a).input m J T x))
      (tile (fun i => (n i, h.tilt ha (b i) (v i))) (h.remainder ha T x)) := by
  rw [(h.base ha).tile_input, tile_tilt, h.smooth]
  apply Fills.mul_left
  let g := (p.e.trans (Gate.assoc ..).symm).trans (Gate.swap ..)
  exact ⟨_, (fun i => (g (v i)).2), by
    rw [anchor_zero, ←Box.W_zero, ←Box.W_zero]
    exact p.b.pull_tile_W_pad _ _ _ g 0 n v⟩

variable [Control H] [Split H] (cap : Caps D x 0 T)
include cap

lemma uncage :
    Uncage T ((p.stage a).input m J T x) (h.remainder ha T x) (h.tilt ha) where
  cold := by
    refine (h.fills ha (fun i : (p.stage a).label M => i.1.1) (fun i => i.1.2) Prod.snd).eq
      ((fills_refl _).plus_left (fills_zero ..)) rfl ?_ ((h.base ha).low h.mark cap)
    rw [tile_mul, valid_tile_iff]
    refine ⟨⟨⟨_, fun i => ((i.1, i.2.1), (h.tilt ha i.1).symm i.2.2), ?_, ?_⟩, trivial⟩,
      fun _ => rfl⟩
    · exact fun _ => Prod.ext rfl (Gate.symm_apply_apply ..)
    · exact fun _ => Prod.ext rfl (Prod.ext rfl (Gate.apply_symm_apply ..))
  hot := by
    rw [tile_tilt, tile_rem, ←mul_assoc, ←mul_assoc]
    congr 1
    symm
    exact ((h.base ha).covers.caps_signal h.mark cap).high.tile_shift _ ⟨id, trivial⟩
      (fun i => by change (_ + _) + i.1.1 = _;abel)

omit [Split H] in
lemma carry_rem (n : I → p.b.Noise) (v : I → M) :
    tile (fun i => (n i, v i)) (h.remainder ha T x) =
      tile (fun i => p.c (v i) + p.bump m.σ (n i) (p.k (v i) - n i)) (p.o.signal J T x) *
      tile (fun i => p.k (v i) - n i) (anchor H p.b.noise.lab T) *
      tile (fun i => (n i, p.u (v i))) (p.b.state H p.smooth T) := by
  rw [tile_rem]
  congr 1
  let y i := m.m (v i) + p.b.node m.σ (n i)
  rw [show (fun i => a.q (m.m (v i)) + (p.stage a).nodeVal m.σ (n i)) =
      (fun i => a.q (y i)) from funext fun i =>
        (ha.add _ (h.addr _).inner _ (p.b.node_mem _ _)).symm]
  refine h.tile_signal ha cap _ _ _ (fun i => ?_)
  rw [bump, sub_add_cancel]
  exact (h.addr _).move h.model.toValid (.refl _)

include h ha
lemma penalty {r : ℝ} (carry : p.CarryOK m.σ T (p.o.signal J T x) r) :
    dist (extract T ((p.stage a).input m J T x)) (p.target J T x) ≤ r ∧
    |deficit T ((p.stage a).input m J T x)| ≤ r * √(rate H p.b.noise.lab) := by
  refine (h.uncage ha cap).consequence cap.le (h.low cap) p.wrap (fun _ => rfl) ?_
  rw [←close_id_iff, tile_push]
  let κ (i : NM p) := p.k i.2 - i.1
  erw [h.carry_rem ha cap (fun i : NM p => i.1) Prod.snd]
  convert carry (fun i => p.c i.2) κ Prod.fst (fun i => p.u i.2) using 1
  change tile κ _ * tile Prod.snd (p.target J T x) = _
  rw [tile_target, mul_assoc, mul_left_comm]
  congr 1
  symm
  refine (p.b.high_state H p.smooth T).tile_shift κ ⟨id, trivial⟩ (fun _ => Prod.ext ?_ rfl)
  exact add_sub_cancel ..

end Valid
end Panel
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
