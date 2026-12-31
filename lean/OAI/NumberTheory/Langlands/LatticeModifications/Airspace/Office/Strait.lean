module

public import OAI.NumberTheory.Langlands.LatticeModifications.Strip
public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace.Dial
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Residents

/-! # Passage through a pole -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Airspace

open Worth Wall Campaign Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {s : Spire l} {Ω : Set (Offset S.n F)}
  {a : Airspace s} {k : Mask S}

variable {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}
  {E : Type*} [Lattice E] [Ranked E] [Lowers E] [OrderBot E]
  {r : Station I l y} {A : Badges} {v : Viewport U}
  {H : Surface (U.Sky (r.poses A)) E} {Z : Finset ℕ} {M : Layout l y Z}

lemma Office.strait (o : a.Office r A v H M)
    (st : ∀ i, s.Stays (r.v i)) (one : ∀ i, v.width i = 1)
    {b : a.Note Ω} {R : ℝ} (rp : 0 < R)
    (hon : (ticketed l Ω k).Honest b.toPacket)
    (prime : (ticketed l Ω k).Prime b.toPacket)
    {x} (hx : x ∈ (o.wharf Ω k).pole b R) :
    x ∈ r.Home U A ∧
      ∀ᶠ z in x.f, o.axis.pair (st z.1) z.2 ∈ a.strip b R := by
  have eq := o.slots
  subst Z
  have sail : o.axis.watch.Sailing r A v a.scene.duo M 1 :=
    ⟨o.hot.valid,o.axis.seen,o.active,one_pos,.of_forall fun i => (one i).ge⟩
  change x ∈ (o.axis.watch.stand o.axis.views M b).sky r A v (R • 1) at hx
  refine ⟨o.axis.country (sail.country hon prime rp hx), ?_⟩
  obtain ⟨_,res⟩ := sail.resident hon prime rp hx
  filter_upwards [res, o.axis.trace_eventually st o.active.ready one rp hx] with z rz labels
  obtain ⟨_,_,_,_,_,nr⟩ := rz
  rw [one_mul] at nr
  exact (mem_strip a).mpr ⟨labels.1, labels.2, Scene.Near.trans nr (o.axis.near_back _ _ _).symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Airspace
