module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CashAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Bond
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Covenant
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Bends.CashLaw

/-! # Redeeming tester charges -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter

open PIT Lab _root_.CategoryTheory
open scoped NNRat

variable {R : Roster} {S : Wall.Shape R} {σ : Type} [Finite σ]
    {I D : Type} {M : Machine I} [AddCommGroup D]
    (Q : Counter S σ) (e : Edict M D Q.ι) (b : Q.E →+ D)

abbrev relief (d : Q.E) := e.relief (b d)

variable [ReliefAPI] {Q e b}

/-- Scalar twist. -/
theorem Bond.twists (h : Q.Bond e b) (p : ℚ≥0) :
    Q.Twists _ (Q.relief e b) (p • Q.costs.scalar) := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zero_smul]
    have k : Test.Push.Law (Q.relief e b) := (ReliefAPI.bends h.basic).law b h.accord.eff
    have : IsIso (Q.relief e b 0).s := k.zero
    exact ⟨inv (Q.relief e b 0).s, fun _ => by infer_instance⟩
  · obtain ⟨a,ga,em⟩ := h.scalar p (pos_iff_ne_zero.mpr hp)
    obtain ⟨η,k,_⟩ := ReliefAPI.sunny a h.basic (h.accord.eff _) ga em
    exact ⟨η,k⟩

variable {n : ℕ}

theorem Bond.handshake (h : Q.Bond e b) (r : e.program.test.Rich n) :
    Q.Handshake _ (Q.relief e b) n where
  healthy := h.healthy
  cone := h.accord.cone
  rich := r
  law := (ReliefAPI.bends h.basic).law b h.accord.eff
  label d t := by
    rw [relief, (ReliefAPI.bends h.basic).relief (h.accord.eff d)]
    let v := t.val.tag
    change qr (e.head.label (v.width + 0) (v.yaw + -b d)) =
      qr (e.head.label v.width v.yaw) + Q.desk.v d
    rw [h.basic.heading.label_add, h.accord.move, map_add]
    rfl
  rank d t := by
    rw [relief, (ReliefAPI.bends h.basic).relief (h.accord.eff d)]
    rfl
  scalar := h.twists
  top := by
    obtain ⟨k,hk,a,ga,em⟩ := h.kill
    obtain ⟨η,t,w⟩ := ReliefAPI.sunny a h.basic (h.accord.eff _) ga em
    exact ⟨k,hk,η,t,w rfl⟩

theorem FullBond.covenant [SquareAPI] [CureAPI]
    (h : Q.FullBond e b) (r : e.program.test.Rich n) :
    Q.Covenant _ (Q.relief e b) n where
  toHandshake := h.toBond.handshake r
  apart {d d'} a {_} _ X kd kd' := by
    let δ : Fin 2 → Q.E := fun i => if i = 0 then d else d'
    refine SquareAPI.apart (fun i => b (δ i)) h.basic (fun i => h.accord.eff _)
      (h.squares _ (.mk (δ := δ) a)) X ?_
    intro i t
    by_cases iz : i = 0
    · subst i
      exact kd t
    · rw [show δ i = d' from ite_eq_right iz]
      exact kd' t
  vanishing d s t p _ _ a := by
    rw [← map_sub] at p
    obtain ⟨_,rd,c⟩ := h.cure _ _ p
    exact CureAPI.vanish s t h.basic rd c a

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter
