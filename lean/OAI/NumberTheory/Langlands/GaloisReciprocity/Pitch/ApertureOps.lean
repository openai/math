module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Reading
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.GaloisReciprocity.Transmission
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.OctaveFrame

/-!
# Using aperture scenes and weather
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

lemma pair_le_beam {S : Static} {X Y : Screen S} (b : Beam X Y)
    (h : ∀ {A} (x : X.Cut A), rk (b.cut x) = rk x)
    {A} (F G : X.Flag A) :
    F.pair G ≤ (b.flag F).pair (b.flag G) := by
  have sq : dist (b.flag F) (b.flag G) ^ 2 ≤ dist F G ^ 2 := by
    have thin := Beam.Thin.single zero_le_one (f := b)
      (fun _ _ _ _ => by rw [h,h,one_mul])
    simpa using thin.dist_sq_le F G
  have norm (P : X.Flag A) : (b.flag P).pair (b.flag P) = P.pair P := by
    have law : (b.flag P).law = P.law := by
      apply Score.law_unique
      exact ⟨inferInstance, fun t => by rw [Beam.ge_flag, h, Score.law_real_Ici]⟩
    rw [Score.pair_self_eq_integral, Score.pair_self_eq_integral, law]
  rw [Score2.dist_eq, Score2.dist_eq, Score.d2_sq (b.flag F).l2 (b.flag G).l2,
    Score.d2_sq F.l2 G.l2, norm, norm] at sq
  linarith

lemma time_step (K : Sky) (p k z j) :
    (step K p k z j).1.toAdd = z.1.toAdd + (j : ℝ) * logPrime p := by
  simp [step, Sky.disp,logPrime]

lemma step_add (K : Sky) (p k z i j) :
    step K p k z (i+j) = step K p k (step K p k z i) j := by
  rw [step,zpow_add,← mul_assoc]; rfl

variable {g : Geo} {p : Nat.Primes} {b : Box}

lemma TrueAt.rebase {τ : Ray g} {c : Arc} {i}
    (h : TrueAt p (pitched p c i) τ) :
    TrueAt p c (rebase i τ) := by
  obtain ⟨z,k,hz,hτ⟩ := h
  refine ⟨step g.K p k z (-i), k, ?_, fun j => ?_⟩
  · rw [time_step,Int.cast_neg,neg_mul,← sub_eq_add_neg]
    exact ⟨lt_sub_iff_add_lt.mpr hz.1, sub_le_iff_le_add.mpr hz.2⟩
  · rw [← step_add, add_comm, ← sub_eq_add_neg]
    exact hτ _

lemma Aperture.Sound.trueAt {a : Aperture g b} (h : a.Sound p)
    {c i} (e : b.band = pitched p c i) (u) :
    TrueAt p c (a.rays i u) :=
  TrueAt.rebase (e ▸ h.attested u)

@[simp] lemma Aperture.rays_self (a : Aperture g b) (i) (u) :
    a.rays i u i = a.addr 0 u := by
  simp [rays,rebase,addr]

lemma Aperture.Sound.cost {a : Aperture g b} (h : a.Sound p) (law : g.F.SlotLaw)
    {A B} (y : g.F.board.Flag A) (D : g.S.Flag B)
    (F : g.Addr → g.S.Flag (A.prod B)) :
    (a.stage y).cost D (F ∘ a.addr 0) ≤
      (g.stage y (g.box .low b)).cost D F := by
  let U := g.stage y (g.box .low b)
  have base : a.beam.flag (U.base D) = (a.stage y).base D := by
    rw [Stage.base, Beam.flag_adjoin]
    change _ = a.scene.adjoin (a.reduce.flag y) D
    rw [reduce,Beam.flag_comp]
  have e := pair_le_beam a.beam h.rk_beam (U.base D)
    ((g.scene (g.box .low b)).draw F)
  rw [base, Scene.Local.draw h.loc (g.scene_sound law _) h.sound] at e
  exact neg_le_neg e

lemma Reading.price_eq {A} (t : Reading g A) (y : g.F.board.Flag A)
    (k : Skyview g) (w : Window) (a : Arc)
    (j : ℕ) (b : Arc) (i) {x} (hx : 0 < x) :
    (t.weather y k w a).price (phased w.p j b) (current w.p j + i) (octave j * x)
      = t.now y k w j b i x := by
  have e : pitchedBox w.p (phased w.p j b) (current w.p j+i) (octave j*x) =
      physical j (pitchedBox w.p b i x) := by
    ext
    all_goals simp [pitchedBox, physical, pitch_current_add, hx, mul_pos (octave_pos j) hx]
  unfold weather now
  dsimp only
  rw [e]

open Filter
open scoped Topology

lemma Frame.read_compare {I : Type} {U : UFrame I} {s : Frame U}
    {g : I → Geo} {A : I → Alphabet} {y : ∀ i, (g i).F.board.Flag (A i)}
    {k : ∀ i, Skyview (g i)} {t : ∀ i, Reading (g i) (A i)}
    {w : Window} {a b : Arc} {j : I → ℕ} (hj : s.Center j)
    (guard : ∀ᶠ i in U.f, (s i).Guarded (phased w.p (j i) b) a)
    (hv : s.Valid (report y k t w a))
    (hf : s.Fair j (report y k t w a))
    (m n : ℤ) {x z : ℝ} (hx : 0 < x) (hd : ∃ l, z = octave l * x) :
    Tendsto (fun i =>
      (t i).now (y i) (k i) w (j i) b m x - (t i).now (y i) (k i) w (j i) b n z)
      U.f (𝓝 0) := by
  have hz : 0 < z := by obtain ⟨l,rfl⟩ := hd; exact mul_pos (octave_pos _) hx
  refine (compare s hj hv hf w.p b w.pos.le guard (Eventually.of_forall fun _ => rfl)
    m n hx hd).congr (fun i => ?_)
  rw [report,Reading.price_eq _ _ _ _ _ _ _ _ hx,Reading.price_eq _ _ _ _ _ _ _ _ hz]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
