module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Pit
import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Concert

/-!
# The paired scripts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Rees Filter Topology
open scoped Ac

set_option autoImplicit false
variable {r : Roster} {I : Type} {S : Wall.Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {U : Lamps B}
  {w : Kiosk B} (o : Opera x y v U w)
  [Serre.Available.{0}]

private def orchestra : Band o o.P.reader.heart where
  left t := t.α
  right t := t.δ
  plays t {p q} f g := (f = 0 ∧ g = 0) ∨ ∃ m a, t.Licensed p q m a ∧
    t.α.map (Poster.cue o p q m) = f ∧ t.δ.map a = g
  start t p hp := t.guestPass p hp

private lemma tuned :
    (orchestra o).Good (crowd o) (fun t => t.mass⁻¹) where
  pos t := inv_pos.mpr t.cash
  left t := Amplifier.scales t.lhs
  right t := Amplifier.scales t.rhs
  score := {
    ident := fun t a =>
      .inr ⟨_,_,t.id_license a,by rw [Poster.cue_id,AF.map_aid]; rfl,AF.map_aid ..⟩
    seq := by
      intro t p q s f g f' g' a b
      rcases a with ⟨rfl,rfl⟩|⟨m,x,h,rfl,rfl⟩
      · exact .inl ⟨Mor.zero_seq _ _,Mor.zero_seq _ _⟩
      rcases b with ⟨rfl,rfl⟩|⟨n,y,k,rfl,rfl⟩
      · exact .inl ⟨Mor.seq_zero _ _,Mor.seq_zero _ _⟩
      · exact .inr ⟨_,_,h.seq k,by rw [Poster.cue_seq,AF.map_seq]; rfl,AF.map_seq ..⟩
    monic := fun t a h => t.entrance_monic a h
    consistent := by
      intro t a b ha hb f g fg
      rcases fg with ⟨rfl,rfl⟩|⟨_,_,h,rfl,rfl⟩
      · exact (Mor.seq_zero ..).trans (Mor.zero_seq ..).symm
      · exact (t.entrance_natural a b ha hb h).symm
    limit := by
      intro a ha
      have h := (Poster.gate o a ha).sub_const (len _ (o.hearer.obj a.notice))
      rw [sub_self] at h
      refine h.congr (fun t => ?_)
      exact congrArg₂ (· - ·) ((Amplifier.scales t.rhs).len_mul _).symm
        ((Amplifier.scales t.lhs).len_eq _).symm
  }

theorem stage (e : Ushers o) : ∃ c : Band o o.P.reader.heart, Tuned c :=
  ⟨orchestra o, tuned o,
    fun _ _ _ => .inl ⟨rfl,rfl⟩,
    fun t a s s' g u u' => .inr ⟨_,_,t.seed_license a s s' g u u',rfl,rfl⟩,
    fun t a b s m go u u' => .inr ⟨_,_,t.line_license e a b s m go u u',rfl,rfl⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
