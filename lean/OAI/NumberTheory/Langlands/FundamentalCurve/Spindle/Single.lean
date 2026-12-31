module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Transceiver.Talk
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Transceiver.Couple

/-!
# Single sleeve theorem
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


section
variable {L : Type*} [SemilatticeSup L] [BoundedOrder L]
  {n : ℕ} (F : FlagChain L n)

private lemma reach (k : Fin (n+1)) (s : Finset (Fin n))
    (h : ∀ i, i ∈ s ↔ i.succ ≤ k) : s.sup F.hi = F.cut k := by
  refine le_antisymm (Finset.sup_le fun i p => F.mono ((h i).mp p)) ?_
  induction k using Fin.cases with
  | zero => rw [F.cut_zero]; exact bot_le
  | succ k => exact Finset.le_sup (f := F.hi) ((h k).mpr le_rfl)

private lemma pred (i) : (Finset.univ.filter (· < i)).sup F.hi = F.lo i :=
  reach F _ _ fun k => by rw [Finset.mem_filter,and_iff_right (Finset.mem_univ k)]; rfl

private lemma cover : Finset.univ.sup F.hi = ⊤ :=
  (reach F (Fin.last n) _ fun _ => iff_of_true (Finset.mem_univ _) (Fin.le_last _)).trans F.cut_last

end

open scoped Ac
open ArithmeticIntersections Filter Topology Var Arith Mirror
variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
variable [U.CI] {N : Ac.{0}} [Tensor N] [TopologicalSpace G]
variable {M : ModeAlg} {π : TimeGroup G → M.Mat}
variable {b : Rack N U R} {r : Rig M b} {H : r.stage.Horizons}

namespace Transceiver

variable (t : Transceiver D π H)

variable {z : Raw U R} {l : Sleeve r.stage z}

private lemma castNet (b0 : Board l.s) {J : Fin l.n → Clear U R}
    (q : ∀ i, Sq (b.room l.s.w l.s.E) (J i))
    (c : ∀ i, Couple l.s (q i) (l.F.lo i) (l.F.hi i)) (e : Loom J) :
    ∃ g : Grading z (amber U R e.hub) (Fin l.n), Fits l g ∧
      ∀ (o : ∀ i, Port D (J i)) (p : Port D e.hub) (x : M.Probe l.s.slot)
        (f : Fin l.n → l.s.slot → Dial M I G),
        p.Valid → t.Nets e (fun i => t.form (o i)) (t.form p) →
        (∀ i, t.Pipe (q i) (o i) x (f i)) → t.Clocked _ g p x f := by
  choose cut cell ker dom ran inject using fun i =>
    t.thread (c i) b0.monic (e.monic i) (e.clean i)
  refine ⟨⟨e.split,cut,fun i => (ran i).trans (e.range i),fun i => (cell i).single,
    ?_,?_⟩,⟨ker,dom⟩,?_⟩
  · intro i
    rw [ker,funext dom,pred]
  · rw [funext dom,cover]
  · intro o p x f v net pipes
    refine ⟨b0,v,?_,fun i => inject i _ _ _ _ (net.fed i) (pipes i)⟩
    rw [t.output_pin]
    exact net.zero fun i => (pipes i).deg

variable [Abel N] [Measured N] [Booth r.stage]

include t in
lemma single (band : l.Band) (h : l.Valid) :
    ∃ s : Walkie D l, s.Ready band H (gain π) (fun _ _ => b.IsClear) := by
  choose J q c using fun i =>
    t.couples l.s (l.F.le i) (h.regular _) (h.regular _)
  obtain ⟨e,pack⟩ := t.assemble J
  obtain ⟨g,fits,bind⟩ := t.castNet
    ⟨h.sheet.monic,by rw [← l.F.cut_last]; exact h.regular _⟩ q c e
  apply t.build_walkie band e.hub g fits
  · exact bind (fun i => .idle D (J i)) _ _ _ (t.law.idle _) pack.hush fun _ => t.off _
  intro k x
  choose o α β raw fee moved using fun i =>
    t.live (q i) x k h.sheet.inhabited
      (by rw [(c i).low]; exact (c i).lo) (by rw [(c i).high]; exact (c i).hi)
  obtain ⟨_,v,f,n,m⟩ := pack.play o (fun i => (raw i).valid) fee
  refine ⟨_,α,β,f,bind _ _ _ _ v n raw,fun u w l => ?_⟩
  exact bind _ _ _ _ (t.law.move v (step l)) (m _ _ (step l)) (fun i => moved i u w l)

end Transceiver

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
