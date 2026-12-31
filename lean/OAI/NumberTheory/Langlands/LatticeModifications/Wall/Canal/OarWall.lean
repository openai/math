module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Tiller
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Winch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Cargo
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Easel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flame
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelFace

/-!
# # Arming an exchange channel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} [ReelBase R] [ChowBM R.k] [Biv (Space R.k)] [ReelLegend R]
  [Crossing R.p R.k R.n R.E] [ChowCharge R.k] [ReelFace R] [SageExchange R]
  {S : Shape R} {r : S.Rattle} {A : Ordnance S} {B : Ordnance r.dst}

lemma arm_wall (hot : r.Hot) {F : r.Flame A} {a n k : ℕ} {q : Eon}
    (lo : q.Valid r.dst a) (hi : q.Valid S a)
    (s : r.Roll A F.M B k n) (h : s.Fair F) (le : (q.l : ℕ∞) ≤ n) :
    Grips (A := A) (B := B) (fun c d => c.g = d.g) lo hi hot.i 0 s.arch le := by
  intro _ _ _ _ u t
  have pay := SageExchange.payload (h.seeded hot)
  have high : (q.l : ℕ∞) ≤ k := le.trans (by exact_mod_cast s.ge)
  let C := channel s.arch u
  obtain ⟨palm,_⟩ := r.face_palm lo hi hot.h rfl rfl _ (C.high t) rfl (C.target le)
    (((lower_wall pay high le).pre u.spMap).congr (tend s.arch u t high) rfl (.refl _))
  exact ⟨{ palm with linked := fun h x _ _ hc hd e => palm.linked h x hc hd (congrFun e _) }⟩
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
