module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Ready.Board
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.ActivationAPI
import OAI.NumberTheory.Langlands.LatticeModifications.BayMoor
import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Offer
import OAI.NumberTheory.Langlands.LatticeModifications.WorthBasic

/-!
Paired probes detecting payment under either toll.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dispatch

open Filter Bay Worth Supply Custodian PIT

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {q : Nat.Primes}
  {l : S.Scope q} {s : Spire l}

private def turn (t : Probe s) (side : Bool) := if side then t.swap else t

private lemma turn_asks (t : Probe s) (side : Bool) :
    (turn t side).req (endslot s side) (endslot s !side) = asks t := by
  cases side
  · exact rfl
  · exact t.req_swap _ _

private lemma adds_toll (side : Bool) (d : s.q.Pair → ℝ) (hd : 0 ≤ d) :
    Adds (d ∘ endslot s side) fun t =>
      ((turn t side).shift d).req (endslot s side) (endslot s !side) where
  nonneg x := hd _
  le t x := by
    rw [← turn_asks t side]
    simp only [Stencil.req, Stencil.shift, Epic.Crate.eraseFee,
      Register.combined, Pi.add_apply, Function.comp_apply]
    have h := hd (endslot s side x)
    simp only [Pi.zero_apply] at h
    grind
  eq t x hx := by
    rw [← turn_asks t side] at hx ⊢
    simp only [Stencil.req, Stencil.shift, Epic.Crate.eraseFee,
      Register.combined, Pi.add_apply, Function.comp_apply] at hx ⊢
    grind
  trivial := by
    rw [show turn (s := s) 0 side = 0 by cases side <;> rfl]
    exact Stencil.req_zero_shift hd _ _

variable [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K}

theorem pleasant [HaveTrajectory] [ShellAPI]
    (H : Fleet R q) (l : S.Scope q) : Ready H l := by
  constructor
  intro s Ω e allows y t I M w h b P r D z disp he savory stage j hj f vf side g vg
  filter_upwards [stage hj f vf side g vg, he.coupon_nonneg hj vf.mem] with nj hs hc a
  have hfixed : Fixed Slide s (e.toll side g) := by
    intro x y hx hy
    cases side
    · exact savory.fixed g vg _ _ hx
    · exact savory.fixed g vg _ _ hy
  have added := adds_toll side (g ∘ e.P.site s.q)
    (fun _ => vg.nonneg he.province.no_credit _)
  obtain ⟨p,hp,hask,hpay⟩ := offer (hs a) savory.menu (hc a) hfixed he.air.sane disp
    slide_ferries added
  refine ⟨fun k => turn (p k) side, ?_, ?_, hpay⟩
  · intro k
    cases side
    · exact ⟨(hp k).west,(hp k).east,(hp k).off⟩
    · exact ⟨(hp k).east,(hp k).west,(hp k).off⟩
  · simpa only [turn_asks] using hask

end OAI.NumberTheory.Langlands.LatticeModifications.Dispatch
