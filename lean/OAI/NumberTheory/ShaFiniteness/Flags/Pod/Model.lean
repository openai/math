module

public import OAI.NumberTheory.EllipticRank.XTR.Lanes

public import OAI.NumberTheory.ShaFiniteness.Flags.Pod.Window

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096


/-- Space for the payload and its regular representation. -/
private def price (W : Window) : ℝ := W.card + (Nat.card (Perm W) : ℝ)

private theorem big_window : ∃ T : fixed Window,
    (∀ A : Window, ★(A ⊆ T)) ∧ ★(price T) ≤ Q 0 := by
  let f : fixed ℕ ⟶ᵢ fixed ℝ := ★(fun n => price (Finset.range n))
  have h (n : ℕ) : f (std n) ≤ Q 0 := by
    have : f (std n) = std (price (Finset.range n)) := by unfold f; standardize; rfl
    rw [this]; trop
  obtain ⟨n,hn,big⟩ := overspill (p := fun n => f n ≤ Q 0) (by legal) h
  refine ⟨★(Finset.range n), fun A => ?_, ?_⟩
  · have b := big (A.sup id + 1)
    standardize with b
    exact fun i hi => Finset.mem_range.mpr
      (lt_of_le_of_lt (Finset.le_sup (f := id) hi) b)
  · unfold f at hn; standardize with hn; exact hn

@[no_expose] def payload : fixed Window := big_window.choose

theorem covers (A : Window) : ★[T := payload](A ⊆ T) := big_window.choose_spec.1 _

@[internal] def Keys : NSA.Obj := ★[T := payload](↥T)

instance : HFinite Keys := by standardize; infer_instance
instance : Nonempty Keys := by
  have h := covers {0}; standardize with h
  exact ⟨⟨_, h (Finset.mem_singleton_self _)⟩⟩

lemma big_keys (m : ℕ) : std m ≤ hcard Keys := by
  have h := covers (Finset.range m)
  standardize with h
  simpa using Finset.card_le_card h

abbrev GroupOnly := HPerm (Packet Keys)
instance : Nonempty GroupOnly := ⟨1⟩
abbrev Slots := Keys ×ᵢ GroupOnly
instance : Nonempty Slots := ⟨ipair (Classical.arbitrary _) 1⟩

lemma sizes : (hcard Keys : ℝˢ) ≤ Q 0 ∧ (hcard GroupOnly : ℝˢ) ≤ Q 0 := by
  have p : ★[T := payload](price T) ≤ Q 0 := big_window.choose_spec.2
  standardize with p
  unfold price at p
  exact ⟨by simp; exact (le_add_of_nonneg_right (by positivity)).trans p,
    (le_add_of_nonneg_left (by positivity)).trans p⟩

lemma slots_bound : (hcard Slots : ℝˢ) ≤ Q 100000000 := by
  have hs : (hcard Slots : ℝˢ) = (hcard Keys : ℝˢ) * hcard GroupOnly := by standardize; simp
  rw [hs]
  trop [sizes]

instance : Testable Keys := (testable_iff_card Keys).mpr (by trop [sizes,Q_below 0])
instance : Testable GroupOnly := (testable_iff_card GroupOnly).mpr (by trop [sizes,Q_below 0])
instance : Testable Slots := (testable_iff_card Slots).mpr (by trop [slots_bound,Q_below 100000000])

def fullMenu : Menu Keys := HFinset.univ GroupOnly

theorem full_mem (p : GroupOnly) : p ∈ fullMenu := by unfold fullMenu; standardize; simp

lemma menu_bound : precision.Mod (hlog (HFinset.card fullMenu + 1)) := by
  have c : HFinset.card fullMenu = hcard GroupOnly := by rw [fullMenu, HFinset.card_univ]
  rw [c]
  have h (n : ℕˢ) : |hlog ((n:ℝˢ)+1)| ≤ n := by
    standardize; rw [abs_of_nonneg (Real.log_nonneg (by simp))]
    simpa using Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < n+1)
  trop [sizes,h (hcard GroupOnly)]

abbrev Samples := Keys ⟶ᵢ Lane Keys lanes

lemma samples_tiny : hcard Samples ≤ tinyHorizon := by
  -- coarse growth bound like XTR.Player.laneTest but for many draws
  have h : (hcard Samples : ℝˢ) =
      hexp (hcard Keys * (lanes * (((hcard Keys:ℝˢ) + 1) * hlog 2))) := by
    standardize
    rw [Real.exp_nat_mul, Real.exp_nat_mul, add_mul, Real.exp_add, one_mul,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
    simp
  have c : Cloud 2 ≤ (horizonN : ℝˢ) := by change _ ≤ horizonH; trop
  have d : ((idx : ℝˢ)+1) *
      (hcard Keys * (lanes * (((hcard Keys:ℝˢ)+1) * hlog 2))) ≤ Slack 2 := by
    unfold lanes; trop [hlog_two,sizes]
  apply le_tinyHorizon
  unfold Cloud at c
  standardize with c d h
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow, h, ← Real.exp_nat_mul]
  push_cast
  exact (Real.exp_le_exp.mpr d).trans c

instance : Testable Samples := testable_of_tiny inferInstance samples_tiny

@[internal] def compress (g : Gate) : GroupOnly := ★[T := payload](T.render g)

lemma on_payload (g : Gate) : ★[T := payload](g.On T) := by
  have h := covers g.bits
  standardize with h
  exact (g.on_iff).mpr h

@[internal] def move : fixed Gate ⟶ᵢ HPerm Slots :=
  ★[T := payload](fun g => (Equiv.refl _).prodCongr (Equiv.mulLeft (T.render g)))

abbrev model : Pod where
  p := {
    I := Keys
    size := by trop [sizes]
    menu := fullMenu
    bound := menu_bound
  }
  hall := {
    I := Slots
    idx := HIdx.classical _
    bound := slots_bound
    move := move
    move_one := by standardize; simp [Window.render_one]; rfl
    move_mul := by
      intro g h
      have hg := on_payload g
      have hh := on_payload h
      standardize with hg hh
      ext
      · rfl
      · simp [Window.render_mul _ hg hh, mul_assoc]
  }

abbrev Path := Lane Keys lanes

instance : Testable Path := XTR.Player.laneTest (by trop [sizes])

@[internal] def vector (a : Vec) : Temp Keys := ★[T := payload](T.readout a)

lemma vector_zero : vector 0 = tempZero Keys := by standardize; rfl

lemma vector_sigma (a b) :
    sigma (vector a) (vector b) = std (Real.sqrt (varianceBits (a-b))) := by
  have h := covers (a-b).support
  standardize with h
  rw [Window.var_eq _ _ _ h]

lemma vector_mod (a : Vec) (i) : precision.Mod (vector a i) := by
  suffices h : |vector a i| ≤ std (∑ j ∈ a.support, |a j|) by trop
  standardize
  by_cases hi : ↑i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => |a j|) (by intros; positivity) hi
  · simp [Window.readout,Finsupp.notMem_support_iff.mp hi]; positivity

@[internal] def subset (neg : Bool) (A : Window) : HFinset Keys :=
  ★[T := payload](T.keysIn neg A)

lemma subset_opp (A : Window) : subset true A = oppSet (subset false A) := by
  standardize; ext; simp [Window.keys]

open Window (totalVec keys)

lemma vector_total (neg) (A : Window) : vector (totalVec neg A) =
    indicator (subset false A) (if neg then -1 else 1) := by
  cases neg <;> simp <;> standardize <;> ext <;>
    simp [Window.readout,totalVec, ones_apply, keys]
  split <;> simp

lemma split_compress {A B : Window} {neg : Bool} {g : Gate}
    (h : ∀ x y, Agree (keys neg A) x y ↔ Agree (keys neg B) (g x) (g y)) :
    ∃ (b : HPerm Keys) (q : GroupOnly),
      compress g = q * sew b ∧ spin b (vector (totalVec neg A)) = vector (totalVec neg B) ∧
      Preserves q (subset neg B) := by
  have hg := on_payload g
  unfold Preserves
  standardize with hg
  exact Window.split_perm _ _ _ _ hg h

end OAI.NumberTheory.ShaFiniteness.Pod
