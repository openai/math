module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster.Airing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster.Concert

/-!
# Decoding by chorus
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster

open AG Space Mint Ordnance Filter Setting Year

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] [ReelBase R] [ReelLegend R]
  [ReelLegible R] [EAPI R.k] [Piezo R.k] [Subsingleton R.I] [CrownAPI S]
  [ReelWarm R] [R.Valid] [Lit A] [ScanAPI R] [Lamp.GlowAPI R]
  {i : R.I} (j : ℕ) {ι : Type} (m : Airing A)

namespace Airing

lemma song_step_eq (w : (m.q.node i Unit).K) : m.q.song i w (m.P.step m.c) = m.sum w := by
  rw [Batch.step,map_sum,Airing.sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul,song_bit _ i _ (m.P.co u) (m.test u) m.large,
    Finset.sum_image (add_left_injective m.k).injOn, ← Finset.sum_attach, ← mul_smul,
    Finset.smul_sum]
  rfl

variable [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]
  [ChowPointAPI R.k]
  (e : ι → (S.profile i).Aux → ℕ) (x : ι → S.Scroll i m.a)
  (B : Finset ι)

private lemma audible [ProperCancel (Space R.k)] :
    ∀ᶠ t : Year A m.a in atTop, ∃ h : m.q ≤ t, ∃ w,
      EO.charge w = (step h i Unit).pull (EO.part j (∑ b ∈ B, m.q.yes.legend i (e b) (x b))) ∧
      t.song i w (m.P.step m.c) =
        ∑ b ∈ B, chorale A i j (e b) (MarkCH.inject A.D.stepRep (x b) (m.P.step m.c)) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    filter_upwards [eventually_ge_atTop m.q] with t h
    have z : t.song i 0 = 0 := by simpa using t.song_add i 0 0
    exact ⟨h,0,by simp,by simp [z]⟩
  | @insert b B not ih =>
    filter_upwards [pure_high A i j (e b) (x b),ih]
    rintro t ⟨u,p⟩ ⟨h,w,q,s⟩
    refine ⟨h,u+w,?_,?_⟩
    · rw [map_add,p,q,Finset.sum_insert not,map_add,map_add,part_step]
    · rw [song_add,LinearMap.add_apply,s,Finset.sum_insert not,inject p.ticket]

variable [BMLaws (Space R.k)] [CycleAPI R.k] [ChargeAPI R.k] [WK.StackAPI R.k]
  [GradeLaw (Space R.k)] [HomogeneousSeeds (Space R.k)]
  (fr : Node.Sifting R.k R.p)

include fr

lemma decodes_sum :
    m.Decodes j (∑ b ∈ B, m.q.yes.legend i (e b) (x b))
      (∑ b ∈ B, chorale A i j (e b) (MarkCH.inject A.D.stepRep (x b) (m.P.step m.c))) := by
  rintro w ⟨t,h,g⟩
  obtain ⟨y,⟨k,u,p,s⟩,⟨_,tune⟩,l⟩ :=
    ((audible j m e x B).and ((m.q.tunes i Unit).and (eventually_ge_atTop t))).exists
  let v := step k i Unit
  have str : v.Strict := strict k i Unit
  have cal : EO.Calibrates v.map str :=
    ⟨fun z => by rw [← str.pull_eq]; exact tune.parts z,
     fun z => by rw [← str.pull_eq]; exact tune.lift z,
     tune.ker⟩
  filter_upwards [fr.projects j cal w] with z hz
  rw [← m.song_step_eq,song_step _ _ _ k,← s]
  refine DFunLike.congr_fun (song_congr _ _ _ _ ?_) _
  dsimp only [v] at hz
  rw [p,← Node.Map.pull_charge,hz,← step_trans h l,Node.Map.pull_trans,Node.Map.pull_trans,g]

lemma decodes {e : (S.profile i).Aux → ℕ} (x : S.Scroll i m.a) :
    m.Decodes j (m.q.yes.legend i e x) (chorale A i j e (MarkCH.inject A.D.stepRep x (m.P.step m.c))) := by
  simpa using decodes_sum j m (fun _ => e) (fun _ => x) {()} fr

end Airing
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster
