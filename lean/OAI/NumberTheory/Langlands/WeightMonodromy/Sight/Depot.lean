module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Foundry
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Radio
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.CircuitAPI.Circuit
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Motion

/-!
# Stock measured permanently at the requested depot

Admissible actions, travel and beam predicates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open Thick EN ArithmeticGeometry.Langlands.Adic Thread Filter Restr Restr.Packet Arrows

variable {K P : GField}

theorem obtain_depot [ShopAPI] (v : FinPlace P) (σ : P →+* Cp v.p)
    (hσ : ∀ x, ‖σ x‖ = v.toPlace.abv x) :
    ∃ S : Stock P, S.emb v = σ ∧ ∀ i, v ∈ S.s i := by
  classical
  choose e he using Stock.exists_emb (P := P)
  let f := Function.update e v σ
  have hf (w x) : ‖f w x‖ = w.toPlace.abv x := by
    by_cases h : w = v
    · subst w; simpa [f] using hσ x
    · simpa [f,h] using he w x
  obtain ⟨s, exh⟩ := Stock.exists_exh P
  choose d paid using fun i => ShopAPI.make P (insert v (s i)) f hf
  exact ⟨⟨f, hf, _, d,
    fun w => (exh w).mono fun i => Finset.mem_insert_of_mem, paid⟩,
    by change f v = σ; simp [f], fun i => Finset.mem_insert_self ..⟩

variable {S : Stock P} {v : FinPlace P} (h : ∀ i, v ∈ S.s i)

def adm (i) : Jets.Admissibility v.p (S.loc v i) :=
  fun _ q j => ((S.shop i).input v (h i)).Permute q.J q.R j

theorem lit [CircuitAPI] [Env] (i) : ∃ chip, BeamOK chip (adm h i) :=
  CircuitAPI.chips ((S.shop i).input v (h i)) ((S.shop i).rated v (h i))

theorem admitAction [PermuteAPI] {d : Drift v.p} (q : d.Trial) (i) :
    ∃ j, ((S.shop i).lift.loc v).Adapted q.J j ∧ j.Patch q.J ∧ adm h i d q j := by
  have t := (S.shop i).rated v (h i)
  exact PermuteAPI.action t.abs t.scale ((S.shop i).input v (h i)) _
    ((S.shop i).isometric (.loc v)) ((S.shop i).jensen v (h i)) q.ac

variable [Jets.MotionAPI]
  [EmAtlasTheorem] [AtlasTheorem] [Win.RoomAPI]
  {r : Request K P} {L : Loom (weights P)}
  {A : Layer r L} {m : S.Limit L} {ds : S.JetSeq}

open Jets MT in
theorem takeoff (hd : ∀ i, ds v i = makeJets (makeOptic ((S.shop i).input v (h i))))
    (hA : A.Agrees m ds) {ρ : Gp v.p → K.G}
    (hg : ∀ g x, S.emb v (GField.incl r.le (ρ g x)) = g • S.emb v (GField.incl r.le x)) :
    ∃ b, A.Kites v b ∧ b.Travels (m.loc v) (adm h) ρ := by
  obtain ⟨b, test, kites⟩ := hA v
  refine ⟨b,kites,MotionAPI.travels _ (ds v) _ (.of_forall fun i => ?_)
    (σ := (S.emb v).comp (GField.incl r.le)) test _ hg⟩
  exact ⟨_, _, (S.shop i).rated v (h i), hd i, fun _ _ _ hj => hj⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
