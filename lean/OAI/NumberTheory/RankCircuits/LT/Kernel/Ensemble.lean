module

public import OAI.NumberTheory.RankCircuits.LT.Kernel.Gram
public import OAI.NumberTheory.RankCircuits.LT.Kernel.Chorus
public import OAI.NumberTheory.RankCircuits.LT.Kernel.Playback

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}

local notation "G" => GL2 (Ade K)

open scoped InnerProductSpace
attribute [local instance] room_light room_open
variable {A T D : Amp (GL2 (Ade K))}

variable {S : Set (Amp (GL2 (Ade K)))} {m : ℕ}

lemma sound_eigen_iff (A : Amp G) (f : voices K s) (b : ℂ) :
    sound s A f = b • f ↔ A.act f.val = b • f.val := by
  rw [← sound_val]
  exact Subtype.ext_iff

lemma sound_power {f : voices K s} {b : ℂ} (e : sound s A f = b • f) (n : ℕ) :
    sound s (A ^ n) f = b^n • f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' A, map_mul, Module.End.mul_apply, ih, map_smul, e,
      smul_smul, pow_succ b]

variable [Fact (0 < s)]

lemma overlap {f g : voices K s} {b c : ℂ} (h : ⟪mic g,mic f⟫_ℂ ≠ 0)
    (ef : sound s A f = b • f) (eg : sound s (star A) g = c • g) :
    b = star c := by
  have e := sound_adjoint A g f
  rw [ef,eg,map_smul,map_smul,inner_smul_right,inner_smul_left] at e
  exact mul_right_cancel₀ h e

/-- An orthonormal ensemble full for the listening vectors. -/
structure Ensemble (s : ℝ) [Fact (0 < s)] (D : Amp G) (S : Set (Amp G)) (m : ℕ) where
  selfadj : star D = D
  panel : PanelReady D S
  soft : Soft s (D^m)
  I : Type
  v : I → voices K s
  orth : Orthonormal ℂ (fun i => mic (v i))
  t : I → ℂ
  tone (i) : sound s D (v i) = t i • v i
  active (i) : t i ≠ 0
  common (i) (A : Amp G) (h : A ∈ S) : ∃ b : ℂ, sound s A (v i) = b • v i
  full (y) (z) (perp : ∀ i, ⟪mic (v i),z⟫_ℂ = 0) : ⟪soft.tap y,z⟫_ℂ = 0

lemma ensemble (e : star D = D) (p : PanelReady D S)
    (hm : 0 < m) (a : Soft s (D^m)) :
    Nonempty (Ensemble s D S m) := by
  let S' := {A | A ∈ S ∨ ∃ n : ℕ, A = D^n}
  have adj A (h : A ∈ S') : star A ∈ S' := by
    rcases h with h|⟨n,rfl⟩
    · exact Or.inl (p.stable A h)
    · exact Or.inr ⟨n, by rw [star_pow,e]⟩
  have commute A (hA : A ∈ S') B (hB : B ∈ S') : Commute A B := by
    rcases hA with h|⟨n,rfl⟩ <;> rcases hB with h'|⟨j,rfl⟩
    · exact p.commute A h B h'
    · exact (p.compatible A h).pow_right _
    · exact (p.compatible B h').symm.pow_left _
    · exact ((Commute.refl D).pow_left _).pow_right _
  obtain ⟨P,c,symm,range,pull,kern⟩ := a.gram
  rw [star_pow,e,← pow_add] at pull
  obtain ⟨w⟩ := chorus mic_inj c symm range
    (B := ⇑(sound s)) (S := S')
    (fun A hA B hB f => DFunLike.congr_fun ((commute A hA B hB).map (sound s)).eq f)
    (fun A h => ⟨star A,adj A h,sound_adjoint A⟩)
    (Or.inr ⟨m+m,rfl⟩) pull
  choose t ht using fun i => w.sing i D (Or.inr ⟨1,(pow_one _).symm⟩)
  refine ⟨e,p,a,w.I,w.v,w.orth,t,ht, ?_,
    (fun i A h => w.sing i A (Or.inl h)),
    fun y z perp => kern z (w.full z perp) y⟩
  intro i zero
  apply w.live i
  rw [pull, sound_power (ht i), zero, zero_pow (by omega), zero_smul, map_zero]

namespace Ensemble

variable (e : Ensemble s D S m)

lemma power (i) :
    sound s (D ^ m) (e.v i) = (e.t i)^m • e.v i :=
  sound_power (e.tone i) _

lemma unit (i) : ⟪mic (e.v i),mic (e.v i)⟫_ℂ = 1 := by
  have h : ‖mic (e.v i)‖ = 1 := e.orth.1 i
  rw [inner_self_eq_norm_sq_to_K,h]
  simp

lemma resonant (i) : ⟪mic (e.v i),mic (e.v i)⟫_ℂ ≠ 0 := by rw [e.unit]; exact one_ne_zero

lemma live (i) : e.v i ≠ 0 := fun h => e.resonant i (by rw [h,map_zero,inner_zero_left])

lemma separate {i j : e.I} {c : ℂ} (h : (e.v i).val = c • (e.v j).val) :
    i = j := by
  have l : mic (e.v i) = c • mic (e.v j) := by
    rw [← map_smul]; exact congrArg mic (Subtype.ext h)
  by_contra ne
  apply e.resonant i
  nth_rw 2 [l]
  rw [inner_smul_right, show ⟪mic (e.v i),mic (e.v j)⟫_ℂ = 0 from e.orth.2 ne, mul_zero]

lemma adj_tone (i) : sound s (star D) (e.v i) = e.t i • e.v i := by
  rw [e.selfadj,e.tone]

lemma real (i) : star (e.t i) = e.t i :=
  (overlap (e.resonant i) (e.tone i) (e.adj_tone i)).symm

lemma knob (i) (h : A ∈ S) :
    ∃ b : ℂ, sound s A (e.v i) = b • e.v i ∧
      sound s (star A) (e.v i) = star b • e.v i := by
  obtain ⟨b,hb⟩ := e.common i A h
  obtain ⟨c,hc⟩ := e.common i _ (e.panel.stable A h)
  exact ⟨b,hb,by rw [overlap (e.resonant i) hb hc, star_star, hc]⟩

/-- Listening detects every nonzero D-eigenfunction of nonzero frequency. -/
lemma hear {f : voices K s} {u : ℂ} (hn : f ≠ 0)
    (hf : sound s D f = u • f) (hu : u ≠ 0) :
    ¬ ∀ x, ⟪e.soft.tap x, mic f⟫_ℂ = 0 := by
  intro h
  simp_rw [Soft.tap_test, sound_power hf] at h
  have eqn : u^m • f = 0 := Subtype.ext (funext h)
  exact smul_ne_zero (pow_ne_zero _ hu) hn eqn

lemma countable : Countable e.I :=
  listen_countable e.orth e.soft.tap_cont
    (fun i => e.hear (e.live i) (e.tone i) (e.active i))

lemma covers {f : G → ℂ} {u : ℂ} (a : Audible s f) (hn : f ≠ 0)
    (hf : D.act f = u • f) (hu : u ≠ 0) :
    ∃ i, e.t i = u ∧ ∀ A ∈ S, ∀ b : ℂ, A.act f = b • f →
      A.act (e.v i).val = b • (e.v i).val := by
  let g : voices K s := ⟨f,a⟩
  have ng : g ≠ 0 := fun h => hn (congrArg Subtype.val h)
  have eg := (sound_eigen_iff D g u).mpr hf
  obtain ⟨i,hi⟩ : ∃ i, ⟪mic (e.v i),mic g⟫_ℂ ≠ 0 := by
    by_contra! h
    exact e.hear ng eg hu (fun x => e.full x _ h)
  refine ⟨i, ((overlap hi eg (e.adj_tone i)).trans (e.real i)).symm,
    fun A h b hb => ?_⟩
  obtain ⟨c,ec,sc⟩ := e.knob i h
  rw [overlap hi ((sound_eigen_iff A g b).mpr hb) sc, star_star]
  exact (sound_eigen_iff ..).mp ec

end Ensemble

end OAI.NumberTheory.RankCircuits.LT.Kernel
