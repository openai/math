module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.ColumnTest
public import OAI.NumberTheory.Langlands.FundamentalCurve.Unary
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowRestrict
import OAI.NumberTheory.Langlands.FundamentalCurve.MeanBound

/-! # Restrict column test and gates -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Scores

open Shadow

variable {G : Ground} {A : Arena G} {k W : Type} [Field k] {P : Pool W} {d : Model k P}
  {s : Scores A d.R} (D : G.Region)

instance [ColumnTest d s] : ColumnTest d (s.restrict D) where
  column_zero hx hc := s.column_zero hx fun i => (s.restrict_clear D).mp (hc i)
  column_depth hx p hg hl := by
    obtain ⟨r, hr, h⟩ := s.column_depth hx p.val
      (fun i => ⟨(hg i).1.of_restrict, (hg i).2.of_restrict⟩) hl
    refine ⟨r, hr, (continuous_subtype_val.continuousAt.eventually h).mono ?_⟩
    exact fun _ k hu => k fun i => ⟨(hu i).1.of_restrict, (hu i).2.of_restrict⟩

private theorem outside [A.Top] {S : Set D.set} {p : D.set} (h : p ∉ D.arena.inc '' S) :
    A.inc p.val ∉ A.inc '' (Subtype.val '' S) := by
  rintro ⟨_, ⟨q, hq, rfl⟩, he⟩
  exact h ⟨q, hq, Subtype.ext (A.inc_injective he)⟩

instance [G.Top] [A.Top] [Gates d s] : Gates d (s.restrict D) where
  localGate {F U l t} hF hU h hl ht := by
    obtain ⟨i,g,hg,hs,h₁,h₂,h₃⟩ := s.localGate
      (hF.image continuous_subtype_val) (D.isOpen.isOpenMap_subtype_val U hU)
      (Set.image_mono h) hl ht
    exact ⟨i,g,hg,hs.restrict D,fun p hp => h₁ p.val ⟨_,hp,rfl⟩,fun _ => h₂ _,
      fun _ hp => h₃ _ (outside D hp)⟩
  profileGate {S h ε} hS ho hc hn he := by
    change Set D.set at S
    let j : (Subtype.val '' S) → D.set :=
      fun p => ⟨p.val, by obtain ⟨_, q, _, rfl⟩ := p; exact q.prop⟩
    let c : (Subtype.val '' S) → S :=
      fun p => ⟨j p, by obtain ⟨_, q, hq, rfl⟩ := p; exact hq⟩
    have cc : Continuous c := (continuous_subtype_val.subtype_mk _).subtype_mk _
    obtain ⟨i,g,hg,hs,h₁,h₂⟩ := s.profileGate (hS.image continuous_subtype_val)
      (D.isOpen.isOpenMap_subtype_val S ho) (hc.comp cc) (fun _ => hn _) he
    exact ⟨i,g,hg,hs.restrict D,fun p => h₁ ⟨p.val.val,_,p.prop,rfl⟩,
      fun _ hp => h₂ _ (outside D hp)⟩
