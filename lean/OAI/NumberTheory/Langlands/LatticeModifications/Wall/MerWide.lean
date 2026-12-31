module

public import OAI.NumberTheory.Langlands.LatticeModifications.SceneAct
public import OAI.NumberTheory.Langlands.LatticeModifications.J.Topology
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TubeAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tune.MixExtend

/-!
# Uniform continuity under rational actions
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.OAI.NumberTheory.Langlands.Witt Gauge Scene Filter Topology

section

variable {G : Ground} (F : FieldOver G)

@[expose] public def FieldOver.specialCast :
    Laurent G.p G.k →+* F.Frame :=
  Frame.of.comp (Laurent.map (algebraMap G.k (unitBall F.K)))

@[expose] public def FieldOver.specialCoset {n : ℕ} {E : Type} :
    Coset n E (WittVector G.p G.k) (Laurent G.p G.k) → Coset n E F.W F.Frame :=
  Coset.map (WittVector.map (algebraMap G.k (unitBall F.K))) F.specialCast
    (fun a => congrArg Frame.of (Laurent.map_of _ a))

private lemma specialMix {a : ℤ} {d : ℝ} {x : Laurent G.p G.k} (h : x.Fil a) :
    F.specialCast x ∈ F.mixFil d a :=
  ⟨_,h.map _,rfl⟩

end

open scoped Laurent.PAdic in
private lemma eventually_j (G : Ground) (n : ℤ) :
    ∀ᶠ g : G.J in 𝓝 1, (matrix (J.gauge g) - 1).Fil n := by
  refine eventually_all.mpr fun e => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have ct : Continuous fun g : G.J => (matrix (J.gauge g) - 1) e i j :=
    (J.continuous_entry e i j).sub continuous_const
  exact (ct.tendsto 1).eventually ((Laurent.isOpen_fil n).mem_nhds (by simp))

variable {R : Roster} (S : Shape R)

public theorem Shape.eventually_near_of_denom [TubeAPI] (b : ℤ) :
    ∀ᶠ g : R.JAll in 𝓝 1, ∀ {F : FieldOver R.toGround} {C : Scene S F}
      (y : C.Tune F.osc) {δ}, 0 < δ → y.Denom δ b →
      C.Near (.const δ) y.toFramed.strings (g • y.toFramed.strings) := by
  obtain ⟨n,hn⟩ := TubeAPI.compare S b 0
  have k : ∀ᶠ g : R.JAll in 𝓝 1, ∀ i, (matrix (J.gauge (g i)) - 1).Fil (n+b) :=
    eventually_all.mpr fun i => by
      have ct : Continuous (fun g : R.JAll => g i) := continuous_apply i
      exact (ct.tendsto 1).eventually (eventually_j R.toGround _)
  filter_upwards [k] with g hg
  intro F C y δ hd hy
  let z := Tune.ofFramed (g • y.toFramed)
  have zp : z.RedNear y n := by
    intro i e u v
    apply Frame.red_fil (div_pos hd (Real.log_pos
      (show 1 < (R.p : ℝ) by exact_mod_cast (Fact.out : R.p.Prime).one_lt)))
    change (matrix (F.gauge (g i) * y.close i) - _) e u v ∈ _
    rw [map_mul,← sub_one_mul]
    have mix : MatFamily.Mix F δ (matrix (F.gauge (g i)) - 1) (n+b) := by
      change MatFamily.Mix _ _ (MatFamily.map F.specialCast (matrix (J.gauge (g i))) - 1) _
      rw [← map_one (MatFamily.map F.specialCast),← map_sub]
      exact fun e u v => specialMix _ (hg i e u v)
    exact (((mix.mul (hy.close i)).mono (by omega)) : MatFamily.Mix F δ _ n) e u v
  obtain ⟨_,_,_,w⟩ := hn (y:=z) hd (.refl _ _) hy ⟨fun _ _ => .refl .., fun _ => .refl ..⟩ zp
  rw [← Framed.strings_smul]
  exact crossNear_iff.mp w.symm

private lemma residueBond (F : FieldOver R.toGround) {b : ℤ} (hb : 1 ≤ b) (d : ℝ) :
    (Scene.residual S F).Bond d b := by
  intro j
  let z := ((Scene.residual S F).tag j).z
  let q := Laurent.pz R.p R.k (-1)
  have hz : z.val = (R.p : F.Frame) := map_natCast _ _
  have hq : z⁻¹.val = F.specialCast q := by
    apply z.isUnit.mul_right_inj.mp
    rw [Units.mul_inv,hz, ← map_natCast F.specialCast, ← map_mul,← Laurent.pz_one,
      show q = Laurent.pz _ _ (-1) from rfl, ← Laurent.pz_add]
    simp
  rw [hq]
  apply specialMix
  rw [← add_sub_cancel_right (-b) 1]
  apply Laurent.fil_pz_mul (a:=1) (x:=q) (b:= -b+1) |>.mp
  rw [show q = Laurent.pz _ _ (-1) from rfl,← Laurent.pz_add,add_neg_cancel,Laurent.pz_zero]
  exact Laurent.one_fil.weaken (by omega)

public theorem Shape.uniform_denom
    (x : R.I → Coset R.n R.E (WittVector R.p R.k) (Laurent R.p R.k))
    {r : ℝ} (hr : 0 < r) :
    ∃ b, ∀ {F : FieldOver R.toGround} {C : Scene S F} (y : C.Tune F.osc)
      {δ}, 0 < δ → (Scene.residual S F).TagsNear C δ →
      (∀ i, Coset.Close (F.depth (r * δ)) (F.specialCoset (x i))
        ((y i).string.lat (Fin.last _))) → y.Denom δ b := by
  choose z hz using fun i => Coset.mk_surjective (x i)
  have k (i) : ∀ᶠ b in atTop, (z i).Bounded b := by
    obtain ⟨b,k⟩ := (z i).exists_bounded
    exact (eventually_ge_atTop b).mono fun _ => k.weaken
  obtain ⟨b,hb,w⟩ := ((eventually_ge_atTop 1).and (eventually_all.mpr k)).exists
  have hp : 1 < (R.p : ℝ) := by exact_mod_cast (Fact.out : R.p.Prime).one_lt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1 / r) hp
  refine ⟨b+n*S.fee b, ?_⟩
  intro F C y d hd ht h
  apply y.widen_denom hd (by omega) ((residueBond S F hb d).near ht) hr hn.le
  intro i
  have hc := h i
  rw [← hz] at hc
  refine ⟨Gauge.map F.specialCast (z i),⟨?_,?_⟩,hc⟩
  · exact fun _ _ _ => specialMix _ ((w i).1 _ _ _)
  · rw [← map_inv]
    exact fun _ _ _ => specialMix _ ((w i).2 _ _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
