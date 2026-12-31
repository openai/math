module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Tiller
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Winch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Cargo
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor.Hearing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Glint
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelTurn

/-!
# # Arming a rotation channel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape Filter

variable {R : Roster} [ReelBase R] [ChowBM R.k] [Biv (Space R.k)] [ReelLegend R]
  [ReelTurn R] {S : Shape R} {r : S.Rotor}
  {A : Ordnance S} {B : Ordnance r.dst}

lemma arm_turn (m : r.Match A B)
    {a b : ℕ} {q : Eon} (lo : q.Valid r.dst a)
    {i u v} (h : (r.wheel i).Ahead u v) (ab : v.length + a ≤ b) :
    ∀ᶠ p : Eon in atTop, (q.l : ℕ∞) ≤ p.l → ∀ hi : p.Valid S b,
    ∀ (n k : ℕ) (M : Model (.plain S k) A.T) (le : (n : ℕ∞) ≤ k),
    (p.l : ℕ∞) ≤ k → ∀ rise, Grips (A := A) (B := B)
      r.Halo lo hi i (-(v.map Step.charge).sum) (m.aspect M le) rise := by
  filter_upwards [r.turn_palm lo h ab] with p turn
  intro qp hi n k M le high rise _ _ _ _ s t
  let P := m.aspect M le
  have e := P.recipient.special.equivariant.together_trans (Layer.equivariant_spBase _)
  have pay := (m.aspect_payload M le).congr rfl (e.pre P.spMap).arr
  obtain ⟨palm,_⟩ := turn hi _ ((channel P s).high t) rfl ((channel P s).target rise)
    (((lower_turn pay high rise qp).pre s.spMap).congr (tend P s t high) rfl)
  exact ⟨palm⟩
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
