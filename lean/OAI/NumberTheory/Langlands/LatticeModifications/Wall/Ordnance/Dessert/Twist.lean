module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Relief
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.CrossingTurn

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

open Shape Canal

variable {A : Ordnance S} {r : S.Rotor} {B : Ordnance r.dst}

lemma backlit_wheel [Subsingleton R.I] [Wheelways R] (m : r.Match A B)
    (body : A.Body) {n k : ℕ} (le : (n : ℕ∞) ≤ k) :
    Backlit A (m.aspect (A.trivial (.plain S k)) le) (wheel r).dot := by
  refine ⟨?_,body,⟨_,Wheelways.runs m _ le,(wheel r).paired⟩,?_⟩
  · intro Y a b h
    refine Model.Map.ext h (a.over.trans ?_)
    rw [h]
    exact b.over.symm
  let M := A.trivial (.plain S k)
  intro C a ha i j meet
  refine ⟨1,Actor.fits_one _,?_,?_⟩
  · have e : ((M.embark (𝟙 _)).arr.app a).val.actor = 1 :=
      (Actor.lower_refl _).trans ha
    erw [raw_actor,Portico.sp_actor,Rotor.Match.aspect_actor,Rotor.Match.envoy,
      e,map_one,map_one,Rotor.actor_one]
    rfl
  · rcases meet with ⟨b,c,h,rfl,rfl⟩ | d
    · exact .inl ⟨b,c,h,rfl, by rw [← Badge.act_inspector,Badge.act_one]⟩
    · right
      rintro ⟨b,h⟩
      exact d ⟨b,h.trans (Actor.Fits.act_one _ _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert
