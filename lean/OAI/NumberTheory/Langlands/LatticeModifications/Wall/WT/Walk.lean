module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Passage
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.OverDoors

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT
open AG Mint Lamp Ordnance Lab

lemma pass_by {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ] {X Y : Node R.k}
    {P : Post (A.usingLabels B.D) σ Unit X} {Q : Post B τ Unit Y} {f s p ride}
    (h : Rails P Q f (fun x y => y.Reads 1 s some x P.U) p ride)
    (i : P.cells) :
    ∀ᶠ k in Q.soon, ∃ l : Post.Pass A P Q f s p i k, ride i k l.map := by
  filter_upwards [h.goes i]
  rintro k ⟨m,r⟩
  obtain ⟨a,b,c,d,e,f⟩ := h.earns r
  exact ⟨⟨m,a,b,c,d,e,f⟩,r⟩

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {σ τ : Type} [Finite σ]
  {d : Dial S σ} {E : A.Edition τ} {H : A.Heat}
  {a : ℕ} {q r : Eon} {i : R.I}
  [ReelBase R] [Subsingleton R.I] [GlowAPI R] [ScanAPI R] [PlateauAPI R] [BlinkLaw R]
    (b : A.Body) (v : d.Valid) {h : q.Valid S a}
include b v

lemma step_walk {k : r.Valid S a} (le : q ≤ r) :
    Walkway (homeStreet A d h i Unit) (homeStreet A d k i Unit) LinearMap.id
      (fun x y => y.Reads 1 0 some x (R.keystone q.t)) (h.step k le i Unit) (h.down k le i Unit) := by
  have p := home_walkway b v (chamber_into A (takes_itself d))
    (GlowAPI.down h k le i Unit) (h.down_band k le i Unit).subset
  rw [Pi.one_apply,R.pitch_one] at p
  exact p

lemma self_walk :
    Walkway (homeStreet A d h i Unit) (homeStreet A d h i Unit) LinearMap.id
      (fun x y => y.Reads 1 0 some x (R.keystone q.t)) (.refl _) (.refl _) := by
  have e := GlowAPI.down h h (le_refl _) i Unit
  rw [h.down_refl] at e
  refine build_walkway _ _ _ _ _ _ b (chamber_valid b v)
    (fun _ => trivial) (fun _ => trivial) (chamber_into A (takes_itself d)) ?_
    (fun _ _ f t => f.stay_glint t.eq_refl)
  intro x y a b e'
  exact GlowAPI.echo e a b (by rwa [Pi.one_apply,R.pitch_one])


lemma rise_walk (send : E.Sends H)
    {g} (into : (A.chamber d).Into E g) (k : 1 ≤ q.l) (mi : H.min ≤ q.l) :
    Walkway (homeStreet A d h i Unit) (overStreet E H h i k Unit) g
      (fun x y => y.Reads 1 0 some x (R.keystone q.t))
      (H.M.lug.view h i k Unit) (.refl _) := by
  have e := GlowAPI.down h h (le_refl _) i Unit
  rw [h.down_refl] at e
  refine build_walkway _ _ _ _ _ _ b (chamber_valid b v) (fun _ => trivial)
    (over_ok send mi) into ?_
    (fun _ y f t => (f.stay_glint t.eq_refl).trans (over_view y).symm)
  intro x y a b e'
  exact GlowAPI.echo e a b (by rwa [Pi.one_apply,R.pitch_one])

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
