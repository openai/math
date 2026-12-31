module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.CrossTurn
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Turntable
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Through

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT

open _root_.CategoryTheory AG Space Filter Lamp Mint Ordnance

variable {R : Roster} {S : Shape R}
  [ChowBM R.k] [Biv (Space R.k)]
  [ReelBase R] [ReelLegend R]
  {σ τ : Type} [Finite τ]
  {A : Ordnance S} {r : S.Rotor} {B : Ordnance r.dst}
  {dA : Dial S σ} {dB : Dial r.dst τ}
  {f : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)} {i : R.I}
  {a b : ℕ} {u v : List (Step R.n R.E)}

/-- One rotation year. -/
structure Spindle (m : r.Match A (mate A B))
    (dA : Dial S σ) (dB : Dial r.dst τ)
    (f : (τ → ℚ) →ₗ[ℚ] (σ → ℚ))
    (h : (r.wheel i).Ahead u v)
    (le : v.length + a ≤ b)
    (q : Years r.dst a B.floor)
    (y : Years S b A.floor) where
  later : q.val ≤ y.val
  rise : (q.val.l : ℕ∞) ≤ y.val.l
  roof : (y.2.1.node i Unit).Roof (q.2.1.node i Unit)
  digs : Digs (homeStreet A dA y.2.1 i Unit)
    (m.aspect (A.trivial (.plain S y.val.l)) rise)
    roof (fun c d => r.Halo c d) (𝟙 _) id dB (r.rollChord A B f)
    (fun x z => z.Reads 1 (-(v.map Step.charge).sum) some x (R.keystone q.val.t))
  pay e x : roof.pull (q.2.1.legend i e x) =
    ((R.p : ℚ) ^ wordDim v) • y.2.1.legend i e
      (x.post (bounded.turned _ _ _ u v h.src h.dst le) rfl)

variable {m : r.Match A (mate A B)}
    {h : (r.wheel i).Ahead u v} {le : v.length + a ≤ b}
    {q : Years r.dst a B.floor} {y : Years S b A.floor}
    (z : Spindle m dA dB f h le q y)

lemma Spindle.door : Post.Door B
    (homePost (mate A B) dB q.2.1 i Unit) (homePost A dA y.2.1 i Unit)
    (r.rollChord A B f) (-(v.map Step.charge).sum) z.roof :=
  ⟨z.digs.rails.permits,keystone_anti R z.later.1⟩

lemma spindles [Subsingleton R.I] [CrossTurn R]
    (a0 : A.WTReady) (b0 : (mate A B).WTReady)
    (inc : (r.symm.dial dB).Includes dA f) :
    ∀ᶠ y in atTop, Nonempty (Spindle m dA dB f h le q y) := by
  obtain ⟨n,geo⟩ := eventually_atTop.1 (CrossTurn.turn r q.2.1 h le)
  filter_upwards [Years.eventually_ge n, Years.eventually_ge q.val,
    Years.eventually_large q.val.l] with y gy ey ly
  have rise : (q.val.l : ℕ∞) ≤ y.val.l := by exact_mod_cast ly.2.2
  obtain ⟨p,d,e⟩ := geo y.val gy y.2.1 rise a0.body b0.body y.2.2 m inc
  exact ⟨ey,rise,p,d,e⟩

lemma turntable (cross : ∀ [Subsingleton R.I], CrossTurn R) : Turntable R := by
  intro S r A B a b m σ τ _ _ dA dB _ _ f inc i u v h _ _ le q
  have := a.unary
  have := cross
  filter_upwards [spindles (m := m) (h := h) (le := le) (q := q) a b inc]
  rintro y ⟨z⟩
  exact ⟨z.roof,z.door,z.pay⟩

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
