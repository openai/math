module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TubeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ScoreTune
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tune.MixExtend

/-!
# Uniform denominator extension near a constant broadcast
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open _root_.OAI.NumberTheory.Langlands.Witt Filter

variable {R : Roster} {S : Shape R} (F : FieldOver R.toGround)

variable (S) in
def broadcastHom (i) : Tags.Hom (S.rationalTags R.k i) ((residual S F).tags i) :=
  (residualHom S F.osc i).comp (Tags.rationalHom _ _ _ (algebraMap R.k (unitBall F.K)))

def broadcast (y : S.RatStrings R.k) : (residual S F).Strings :=
  fun i => (y i).map (broadcastHom S F i)

private lemma debt_of_bounded {g : Gauge R.n R.E (Laurent R.p (unitBall F.K))}
    {b : ℤ} (h : g.Bounded b) (d : ℝ) :
    Gauge.Debt F d (Gauge.map Frame.of g) b := by
  constructor
  · exact fun _ _ _ => ⟨_,h.1 _ _ _,rfl⟩
  · rw [← map_inv]
    exact fun _ _ _ => ⟨_,h.2 _ _ _,rfl⟩

private lemma residual_bond (d : ℝ) {b : ℤ} (hb : 1 ≤ b) :
    (residual S F).Bond d b := by
  intro j
  let a := Laurent.pz R.p (unitBall F.K) (-1)
  have ha : a.Fil (-1) := Laurent.fil_iff.mpr ⟨1, by rw [map_one,mul_one]⟩
  refine F.mixFil_anti le_rfl (neg_le_neg hb) ⟨_,ha,?_⟩
  suffices h : (((residual S F).tag j).z⁻¹).val = Frame.of a by rw [h]
  apply ((residual S F).tag j).z.isUnit.mul_left_cancel
  rw [Units.mul_inv]
  change 1 = algebraMap F.W F.Frame R.p * _
  have he : Laurent.pz R.p (unitBall F.K) 1 = R.p := by
    simpa only [Nat.cast_one,pow_one] using
      Laurent.pz_natCast (p := R.p) (R := unitBall F.K) 1
  rw [map_natCast,← map_natCast Frame.of R.p,← map_mul,← he]
  unfold a
  rw [← Laurent.pz_add,add_neg_cancel,Laurent.pz_zero,map_one]


theorem extendRadio (y : S.RatStrings R.k) (r : ℝ) (hr : 0 < r) :
    ∃ b : ℤ, ∀ {F : FieldOver R.toGround} {C : Scene S F} (x : C.Tune F.osc) {δ : ℝ},
      0 < δ → C.TagsNear (residual S F) δ →
      CrossNear (.const (r*δ)) x.toFramed.strings (broadcast F y) →
      x.Denom δ b := by
  choose g hg using fun i => Coset.mk_surjective ((y i).lat (Fin.last _))
  have : ∀ᶠ b in atTop, ∀ i, (g i).Bounded b := by
    rw [eventually_all]
    intro i
    obtain ⟨b,h⟩ := (g i).exists_bounded
    exact (eventually_ge_atTop b).mono (fun _ => h.weaken)
  obtain ⟨b,hb,hg'⟩ := ((eventually_ge_atTop 1).and this).exists
  have hp : 1 < (R.p : ℝ) := by exact_mod_cast (Fact.out : R.p.Prime).one_lt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1 / r) hp
  refine ⟨b+n*S.fee b, ?_⟩
  intro F C x δ hδ ht h
  apply x.widen_denom hδ (by omega) ((residual_bond F δ hb).near ht.symm) hr hn.le
  intro i
  have hi := h.symm.lat i (Fin.last _)
  rw [broadcast, Tags.String.map_lat, ← hg] at hi
  exact ⟨_,debt_of_bounded F ((hg' i).map (algebraMap R.k (unitBall F.K))) δ,hi⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
