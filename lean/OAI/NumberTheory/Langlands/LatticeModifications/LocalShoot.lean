module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Casting
public import OAI.NumberTheory.Langlands.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainFlash
import OAI.Combinatorics.Langlands.GapSup

/-!
# Gallery exposure at any requested terrain center
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ProbabilityTheory _root_.MeasureTheory
open scoped Ac

namespace Rates

open Combinatorics.Langlands

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C]
  [Measured C] [LengthComplete C]
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
  {D : Vox A p C} {L : Lab K}

lemma exists_encloses (h : D.RankLaw) (m : Micro) (B E : ℝ) (n : Net D.geo L) :
    ∃ k, Encloses D m B E k n := by
  let f i := D.score (n.ray i)
  let k i := sensorCut B E (n.loss i) (f i)
  refine ⟨Finset.univ.sup k, f, ?_, fun i => Finset.le_sup (f := k) (Finset.mem_univ i),?_⟩
  · intro i
    refine ⟨0,by change 0 ≤ _; positivity, ?_⟩
    change (f i).diffLaw (f i) = _
    rw [(f i).realizes.diffLaw (f i).realizes]
    simp [(f i).law_unique (h.score _), Measure.map_const]
  · simpa [gap, Sb.rk_bot] using gap_sup_left Finset.univ k ⊥

end Rates

end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Supply Rates EN _root_.Filter
open scoped Ac

variable [GenericKit.{0}] [VelocityKit.{0}] {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}

variable {f : Face} {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {T : Terrain l y} {m : Micro} {w : Stock m}

private lemma haze (rank : o.vox.RankLaw) (q : Shot S f w) (c : T.Center f)
    (b : Band S.chassis q.R) (B' L : ℝ) : ∃ k, q.Hazy (o := o) c b B' L k := by
  choose k hk using fun i => exists_encloses rank m B' (b.energy o.choir m q.g (some i))
    ((q.net i).net b o.choir q.g i c)
  exact ⟨k,fun i _ => hk i⟩

/-- License and local existence for every request fitting the given cutoff.
No compatibility with a remote detector required. -/
def RollCall (o : Outpost B) (l : S.Scope o.p) (t : Tuner) (z : ℝ) : Prop :=
  ∀ {y} {T : Terrain l y} {f m} {w : Stock m} (c : T.Center f)
    {r : Request S f w}, r.Fits B t z → ∃ a : Optic o S w, r.Acts t c a

variable {t : Tuner} {z : ℝ}

lemma RollCall.of_sponsor {serve : Outpost B → Prop} {N}
    (h : ArchFlash.Sponsor S t serve N z) (ho : serve o) (rank : o.vox.RankLaw) :
    RollCall o l t z := by
  intro y T f m w c r hr
  cases r with
  | raw q =>
    obtain ⟨M,a,_,e⟩ := h.raw hr.1 hr.2
    obtain ⟨k,hk⟩ := haze rank q c (q.hire.raw t S.chassis) (rawCap m) m.coarse
    exact ⟨_, M, _, k, (e o ho).1, rfl, hk⟩
  | heat q s p =>
    obtain ⟨M,a,_,e⟩ := h.heat hr.1 hr.2
    obtain ⟨k,hk⟩ := haze rank q c (q.setup s p B t).band (cap s) (body s)
    exact ⟨_,_,(e o ho).1 k, rfl, hk⟩

lemma RollCall.plays (h : RollCall o l t z) (c : T.Center f) (g : Gallery S f w)
    (ok : ∀ r ∈ g, r.Fits B t z) :
    ∃ a : Optic o S w, g.Shows t c a ∧ g.Prudent t c a := by
  choose b hb using fun r : g => h c (ok r r.2)
  refine ⟨_, fun r hr => ⟨_, Camera.plays b ⟨r,hr⟩, hb _⟩, ?_⟩
  intro d s k he
  refine (Camera.loss_joint ..).trans ((Finset.sum_le_sum
    (fun (r : g) _ => he _ r.2 _ (hb r))).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]

end OAI.NumberTheory.Langlands.LatticeModifications.Point
