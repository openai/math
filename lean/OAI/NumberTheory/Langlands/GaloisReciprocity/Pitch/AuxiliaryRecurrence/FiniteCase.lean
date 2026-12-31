module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.NarrowBeams
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Pick
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Fit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps

/-!
# Finite auxiliary recurrence
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

namespace AuxiliaryRecurrence

lemma board_left {K : Sky} {S : Static} {F : Surface K S} (h : F.Sound)
    {X Y} {d : Shot} (hd : d.On X Y) (hd' : 0 < d.area X Y)
    {A} (x : F.board.Cut A) :
    rk ((F.left d X Y).cut ((F.reduce X).cut x)) = rk x := by
  let k : NNReal := ⟨rk x,rk_nonneg x⟩
  have e : (F.occ ((F.reduce X).cut x)).toFun =ᵐ[K.κ] (k • X.thick).toFun :=
    h.occ_reduce X x
  apply mul_left_cancel₀ hd'.ne'
  rw [h.area_left hd, d.contact_congr e (Filter.EventuallyEq.refl ..), Shot.contact_smul_left]
  exact mul_comm _ _

variable {s : Scale} {g : Geo} {A : Alphabet} {y : g.F.board.Flag A}
    {R : ℝ} {v : Volley} {a : Arc}

def width (s : Scale) : ℝ := 504 * s.d

def slip (s : Scale) (R : ℝ) : ℝ := (1 + 100*s.d) * Real.sqrt (err s R)

def fee (s : Scale) (R : ℝ) : ℝ := 7 * (4*s.d) * (2*R) * R + err s R

structure Round (s : Scale) (g : Geo) {A} (y : g.F.board.Flag A) (R : ℝ)
    (b : Box) (d : Side) (f : Forum g) : Prop where
  valid : f.Valid s d b
  remote {j} (hj : 2 ≤ j) (hu : j ≤ s.m) :
    ∃ w, Bridge (g.stage y (g.box d (f.target j))) (f.stage y)
      (f.addr j) w (width s) (slip s R)

def Holds (s : Scale) (g : Geo) {A} (y : g.F.board.Flag A) (R : ℝ)
    (b : Box) (f : Forum g) (t : Probe g A) : Prop :=
  |t.slot y .low b - f.cost y 0 t| ≤ fee s R

section
variable (h : Hub s g y v.center R a) (hv : v.Aux s a) (hp : g.K.good v.p)
include h hv hp

private lemma narrow {j} (hj : 1 ≤ j) (hu : j ≤ v.n) :
    Narrow (v.left g j) (4*s.d) ∧ Narrow (v.right g j) (4*s.d) := by
  have e : Real.exp v.center.band.len ≤ 1 + 4*s.d :=
    (exp_len _).trans (by linarith [h.mini.2])
  have pos := mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) s.d_pos.le
  have fit := hv.toConcentric.fit hj hu
  exact ⟨⟨pos, fun A _ _ hxy =>
      (fit.left h.sound (v.on hp hj) A hxy).trans
      (mul_le_mul_of_nonneg_right e (sub_nonneg.mpr (rk_mono hxy)))⟩,
    ⟨pos, fun A _ _ hxy =>
      (fit.right h.sound (v.on hp hj) A hxy).trans
      (mul_le_mul_of_nonneg_right e (sub_nonneg.mpr (rk_mono hxy)))⟩⟩

private lemma remote {f : Forum g} (sound : f.scene.Sound) (rank : f.scene.rank = 1)
    {j} (hj : 1 ≤ j) (hu : j ≤ v.n)
    (w : Beam (v.lens g j) f.scene.toScreen)
    (eb : f.beam = (w.comp (v.left g j)).comp (g.F.reduce (v.start g.K)))
    (bd : ∀ A, RankBound (@w.cut A) (v.area j / v.area 1))
    (loc : (g.scene _).Local f.scene (f.addr j) (w.comp (v.right g j)))
    (gap : rangeGap y v j ≤ err s R) :
    Bridge (g.stage y (v.remote g.K j)) (f.stage y) (f.addr j)
      (w.comp (v.right g j)) (width s) (slip s R) := by
  have full := (div_le_iff₀ (v.area_pos 1)).mpr (hv.full hj hu)
  have pos : 0 ≤ 100*s.d := mul_nonneg (by norm_num) s.d_pos.le
  have wn : Narrow w (100*s.d) :=
    ⟨pos, fun A _ _ hxy => (bd A hxy).trans
      (mul_le_mul_of_nonneg_right full (sub_nonneg.mpr (rk_mono hxy)))⟩
  refine ⟨g.scene_sound h.sound.toSlotLaw _,sound,rank,
    wn.comp (narrow h hv hp hj hu).2 ?_,loc,?_⟩
  · unfold width; nlinarith [h.large.d_le,s.d_pos]
  · change dist _ (f.beam.flag y) ≤ _
    rw [eb, Beam.flag_comp, Beam.flag_comp, Beam.flag_comp, dist_comm]
    exact (wn.dist_le _ _).trans <| mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le gap) (by positivity)

private lemma holds {f : Forum g} (sound : f.scene.Sound) (rank : f.scene.rank = 1)
    (w : Beam (v.lens g 1) f.scene.toScreen) (ex : w.Exact)
    (er : ∀ {A} (x : (v.lens g 1).Cut A), rk (w.cut x) = rk x)
    (eb : f.beam = (w.comp (v.left g 1)).comp (g.F.reduce (v.start g.K)))
    (loc : (g.scene _).Local f.scene (f.addr 0) (w.comp (v.left g 1)))
    {t : Probe g A} (ht : t.Ranged R) (ct : center y v t ≤ err s R) :
    Holds s g y R v.center f t := by
  let U := g.stage y (v.start g.K)
  let V := f.stage y
  let l := v.left g 1
  let F := U.base t.D
  let G := U.draw t.F
  have eb' : (w.comp l).flag F = V.base t.D := by
    change (w.comp (v.left g 1)).flag ((g.F.slot (v.start g.K)).adjoin
      ((g.F.reduce (v.start g.K)).flag y) t.D) = _
    rw [Beam.flag_adjoin, ← Beam.flag_comp, ← eb]
    rfl
  have us : U.Sound := g.scene_sound h.sound.toSlotLaw _
  have eg : (w.comp l).flag G = V.draw (t.F ∘ f.addr 0) :=
    Scene.Local.draw loc us sound _
  have hf : F.InRange (-(2*R)) (2*R) := base_range _ h.range ht.basic
  have hg : G.InRange (-R) R := us.draw_inRange ht.draw
  have lr : (v.lens g 1).rank = 1 := (h.sound.lens_rank (v.on hp le_rfl)).mpr <|
    (hv.toConcentric.area g.K le_rfl hv.one).symm ▸ v.area_pos 1
  have p2 := mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) h.radius

  change |-(F.pair G) - -((V.base t.D).pair (V.draw (t.F ∘ f.addr 0)))| ≤ fee s R
  rw [← eb', ← eg, Beam.flag_comp, Beam.flag_comp,
    pair_exact ex er rank p2 h.radius (l.flag_inRange hf) (l.flag_inRange hg)]
  have ln : Narrow l (4*s.d) := (narrow h hv hp le_rfl hv.one).1
  have cost := abs_le.mp (ln.transfer lr p2 h.radius hf hg)
  change l.rebate F G ≤ _ at ct
  unfold fee
  rw [abs_le]; constructor <;> linarith [l.rebate_nonneg F G]

private lemma round (nest : g.Nesting)
    (gaps : ∀ j, 2 ≤ j → j ≤ s.m → rangeGap y v j ≤ err s R) :
    ∃ f : Forum g, f.p = v.p ∧ Round s g y R v.center v.reach f ∧
      ∀ t : Probe g A, t.Ranged R → center y v t ≤ err s R → Holds s g y R v.center f t := by
  obtain ⟨f,ep,et,align,sound,rank,w,ex,er,eb,loc,rem⟩ :=
    nest v hp hv.toConcentric
  refine ⟨f,ep,⟨⟨sound,rank,?_, hv.count ▸ align, ep.symm ▸ hv.range, ep.symm ▸ hp,?_⟩,?_⟩,
    fun _ => holds h hv hp sound rank w ex (@er) eb loc⟩
  · intro A x
    rw [eb, Beam.cut_comp, Beam.cut_comp, er]
    exact board_left h.sound (v.on hp le_rfl)
      ((hv.toConcentric.area g.K le_rfl hv.one).symm ▸ v.area_pos 1) x
  · intro j hj hu
    rw [et]
    exact hv.remote hj (hv.count.symm ▸ hu)
  · intro j hj hu
    rw [et]
    have hu' : j ≤ v.n := hv.count.symm ▸ hu
    obtain ⟨w',ew,bd,loc'⟩ := rem j hj hu'
    exact ⟨_,remote h hv hp sound rank (by omega) hu' w' (ew.symm ▸ eb)
      bd loc' (gaps j hj hu)⟩

end

theorem finite_round {b : Box} {d : Side} (sub : PayAdd) (law : g.F.Sound) (nest : g.Nesting)
    (mid : s.Mid b) (mini : s.Mini b.band) (h : s.Large) (hr : s.M ≤ R)
    (budget : g.C.Budget s R) {r} (rR : r ≤ R) (act : s.Activated g r y)
    (P : Finset Nat.Primes) (range : ∀ p ∈ P, s.Range d p)
    (good : ∀ p ∈ P, g.K.good p)
    (supply : 20 * s.M * s.d * s.P d ≤ P.card)
    {t₀ t₁ : Probe g A} (h₀ : t₀.Ranged R) (h₁ : t₁.Ranged R) :
    ∃ f : Forum g, Round s g y R b d f ∧ f.p ∈ P ∧
      Holds s g y R b f t₀ ∧ Holds s g y R b f t₁ := by
  obtain ⟨a,ha⟩ := hub sub law mid mini h hr budget rR act
  obtain ⟨p,hp,hv,e₀,e₁,gaps⟩ := pick ha h₀ h₁ P range good supply
  obtain ⟨f,ep,u,k⟩ := round (v := s.volley d b p) ha hv (good p hp) nest gaps
  exact ⟨f,u,by rw [ep]; exact hp,k _ h₀ e₀,k _ h₁ e₁⟩

end AuxiliaryRecurrence
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
