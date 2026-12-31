module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Skyfall.DeepPlate
public import OAI.NumberTheory.Langlands.LatticeModifications.Standing

/-!
# Extract a single coast with all response estimates
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign
open Wall Scene Sampling Filter Set _root_.Topology Gale

universe u
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {U : UFrame I} {r : Station I l y} {a : Badges} {P : Reserve}
  {B : Type} [Fintype B] [DecidableEq B]
  {Q : Shape (l.roster B)} {C : Scene Q l.field}
  {w : Watcher r.v Q} {hv : w.view.Views a.slots} {L : Lens C}
  {β : I → ℝ} {ω : Arrays S a.slots} {H : ℝ} {s : Skyfall r U a ω β H}

namespace Skyfall

lemma exchange {i : I} {k n : ℕ} {X Y : r.poses a i} (hx : r.Allows a k i X)
    (off : Y.offset = X.offset) (tier : Y.Tier n) : r.Allows a n i Y :=
  ⟨tier, by simpa only [Venue.Pose.Inside,off] using hx.inside⟩

lemma climate (X : ∀ i, r.poses a i) {k} (hx : ∀ᶠ i in U.f, r.Allows a k i (X i))
    {M N} (le : M ≤ N) {ε} (he : ε ∈ Icc 0 1) :
    ∀ᶠ i in U.f, ClimateAt (s.rain i) (r.AllowsMark a N i) ε k M (X i) := by
  filter_upwards [s.nonneg,s.chime,hx] with i nonneg chime ok
  exact {
    nonneg
    invariant := chime.1
    remark := Station.AllowsMark.remark
    error := he
    tier := ok.tier
    admits := fun eq tier => ((exchange ok eq tier).mono le).mark
  }

private lemma error {b H ε : ℝ} (hb : 0 < b) (hp : 0 < H) (he : 0 < ε) :
    ∃ e ∈ Ioc (0:ℝ) 1, e*b ≤ ε ∧ e*(2*H) ≤ ε := by
  refine ⟨min (min (ε/b) (ε/(2*H))) 1,⟨by positivity,min_le_right ..⟩,?_,?_⟩ <;>
    apply (le_div_iff₀ (by positivity)).mp <;> apply min_le_of_left_le
  · exact min_le_left ..
  · exact min_le_right ..

theorem coast [U.CI] [TuningAPI] (s : Skyfall r U a (r.votes a P) β H)
    (t : Trained r a U P w hv L)
    (hw : Thick β U)
    (unary : a.slots.card = 1)
    (wind : l.Upwind)
    (X : ∀ i, r.poses a i) {k b} (hx : ∀ᶠ i in U.f, r.Allows a k i (X i))
    (low : ∀ᶠ i in U.f, s.rain i (X i) ≤ β i * b) :
    Nonempty (s.Coast w hv L b) := by
  have cardZ : Fintype.card a.slots = 1 := by simpa
  have cardB : Fintype.card B = 1 := (Fintype.card_congr hv.index).trans cardZ
  obtain ⟨j,one⟩ := Fintype.card_eq_one_iff.mp cardB
  have single : ∀ i, i = hv.index j := by
    intro i
    obtain ⟨j',rfl⟩ := hv.index.surjective i
    rw [one j']
  have hz := (hv.index j).2
  obtain ⟨ξ,d',p₀,request⟩ := wind r.v0 (r.votes a P) (hv.index j) single
    (t.valid.legal _ hz).openQuake (t.valid.legal _ hz).neutral (w.view.side j)
  obtain ⟨x,ex⟩ := t.sees.mono_anchor j one ξ
  obtain ⟨p,hp,b₀,hb,d,tune⟩ := t.tuned
  obtain ⟨c,hc,req⟩ := request (max p p₀) (le_max_right ..)
  obtain ⟨m,req⟩ := req k
  apply coastline (K := 2*c) (m := m) (x := x) X
  intro n ε he
  obtain ⟨M,req⟩ := req (max m n)
  let N := max M (max b₀ (max m n))
  have le : M ≤ N := le_max_left ..
  obtain ⟨e,em,steep,slack⟩ := error (show 0 < (b₀:ℝ) by positivity) s.height_pos he
  have pp : 0 ≤ max p p₀ := hp.le.trans (le_max_left ..)
  filter_upwards [hx,low,t.sync d',tune,t.complete,t.close_rep d,
      s.forecast hw pp N e em.1,s.climate X hx le (Ioc_subset_Icc_self em)]
    with i hi low sync ti complete close fc climate
  obtain ⟨ti⟩ := ti
  obtain ⟨f⟩ := fc
  obtain ⟨g,X',_,up,cross⟩ := req N le (r.v i) (sync _) _ _ _ _ f _ climate
  have pl : Plate L X' ti g :=
    ⟨complete,close,(exchange hi up.offset up.tier).mono (by unfold N; omega),
      by unfold N; omega,le_max_left ..⟩
  refine ⟨X', sample_of_up pl up ?_ (le_max_left ..) (le_max_right ..)
    (by unfold N; omega) hc steep slack low⟩
  exact t.sees.mono_cross hv (w.sees i) j one X' (by rw [ex]; exact cross)

end Skyfall
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
