module

public import OAI.NumberTheory.RankCircuits.PriceGeometry.Basic
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Limit

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology
open scoped Classical

variable {S T U K X : Type} [Field K] {v : AbsoluteValue K ℝ}
  {W : Finset S → ℝ}

variable {I : Type*}

lemma scaleBot_eq_pow {r : ℝ} (hr : r ≠ 0) (x : WithBot ℝ) :
    scaleBot r x = logBot (expBot x ^ r) := by
  induction x with
  | bot => simp [hr]
  | coe x =>
    simp [Real.rpow_def_of_pos (Real.exp_pos _), mul_comm,scaleBot_coe]

lemma tendsto_scaleBot {l : Filter I} {r : ℝ} {x : WithBot ℝ}
    {s : I → ℝ} {y : I → WithBot ℝ}
    (hr : 0 < r) (hs : Tendsto s l (𝓝 r)) (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun i => scaleBot (s i) (y i)) l (𝓝 (scaleBot r x)) := by
  rw [scaleBot_eq_pow hr.ne']
  refine Tendsto.congr' ?_ ((continuous_logBot.tendsto _).comp
    (((continuous_expBot.tendsto _).comp hy).rpow hs (.inr hr)))
  filter_upwards [hs.eventually (eventually_gt_nhds hr)] with i hi
  exact (scaleBot_eq_pow hi.ne' _).symm

lemma tendsto_soft {J : Type*} [Fintype J] {l : Filter I} {r : ℝ}
    {x : J → WithBot ℝ} {s : I → ℝ} {y : I → J → WithBot ℝ}
    (hr : 0 ≤ r) (hs : Tendsto s l (𝓝 r)) (hn : ∀ᶠ i in l, 0 ≤ s i)
    (hy : ∀ j, Tendsto (fun i => y i j) l (𝓝 (x j))) :
    Tendsto (fun i => soft (s i) (y i)) l (𝓝 (soft r x)) := by
  rcases eq_or_lt_of_le hr with rfl|hp

  · have h0 : Tendsto (fun i => soft 0 (y i)) l (𝓝 (soft 0 x)) :=
      ((continuous_soft hr).tendsto _).comp (tendsto_pi_nhds.mpr hy)
    have h1 : Tendsto (fun i => soft 0 (y i) + ↑(s i * Real.log (Fintype.card J))) l
        (𝓝 (soft 0 x)) := by
      simpa [Function.comp_def] using h0.add ((WithBot.isEmbedding_coe.continuous.tendsto _).comp
        (hs.mul_const (Real.log (Fintype.card J))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 h1 ?_ ?_
    · filter_upwards [hn] with i hi
      rw [soft_zero]
      exact Finset.sup_le fun j _ => le_soft hi _ j
    · filter_upwards [hn] with i hi
      exact soft_le_add_log_card hi (fun j => le_soft hr _ j)
  · simp only [soft,ite_eq_right hp.ne']
    refine Tendsto.congr' ?_ (tendsto_scaleBot hp hs ((continuous_logBot.tendsto _).comp
      (tendsto_finsetSum _ fun j _ => (continuous_expBot.tendsto _).comp
        (tendsto_scaleBot (inv_pos.mpr hp) (hs.inv₀ hp.ne') (hy j)))))
    filter_upwards [hs.eventually (eventually_gt_nhds hp)] with i hi
    rw [ite_eq_right hi.ne']
    rfl


lemma width_move (p : Price W v) [Fintype T] [Nonempty T]
    (f g : T → S) {D : ℝ} (h : ∀ i, p.d (f i) (g i) ≤ D) :
    |W (Finset.univ.image f) - W (Finset.univ.image g)| ≤ Fintype.card T * D := by
  let L := Layout.shared (@id T) (Fin 2)
  let t := shared T (Fin 2) K
  have eqn (f : T → S) :
      p.real (L.map f) t = W (Finset.univ.image f) * Real.log 2 := by
    have hh := (p.pull f).val_shared (@id T) (Fin 2)
    simpa [FlexPrice.real,pull_val,L,t] using congrArg (WithBot.unbotD 0) hh
  have hh := p.move_le L t f g (fun i _ => h i)
  rw [eqn,eqn, ← sub_mul, abs_mul, abs_of_pos (Real.log_pos (by norm_num : (1:ℝ)<2))]
    at hh
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow, Nat.card_eq_fintype_card,
      ← mul_assoc, mul_comm D] at hh
  exact le_of_mul_le_mul_right (by simpa using hh) (Real.log_pos (by norm_num : (1:ℝ)<2))


lemma width_le (p : Price W v) (a : S) {s : Finset S} (hs : s.Nonempty)
    {D : ℝ} (h : ∀ i ∈ s, p.d i a ≤ D) :
    W s ≤ s.card * D := by
  have := hs.to_subtype
  have hh := le_of_abs_le (p.width_move ((↑) : s → S) (fun _ => a) (fun i => h i i.2))
  rw [show Finset.univ.image ((↑) : s → S) = s by ext; simp] at hh
  rw [show Finset.univ.image (fun _ : s => a) = {a} by ext; simp [eq_comm]] at hh
  simpa [p.width_singleton] using hh

lemma eventually_width_le {Ws : I → Finset S → ℝ} (l : Filter I)
    (ps : ∀ i, Price (Ws i) v)
    (hb : ∀ a b, ∃ C, ∀ᶠ i in l, (ps i).d a b ≤ C)
    {s : Finset S} (hs : s.Nonempty) :
    ∃ C, ∀ᶠ i in l, Ws i s ≤ C := by
  let a := hs.choose
  choose C hC using fun x => hb x a
  refine ⟨s.card * s.sup' hs C, ?_⟩
  filter_upwards [eventually_all.mpr (fun x : s => hC x)] with i hi
  exact (ps i).width_le a hs (fun x hx => (hi ⟨x,hx⟩).trans (Finset.le_sup' _ hx))


lemma eventually_val_le {Ws : I → Finset S → ℝ} (l : Filter I)
    (ps : ∀ i, Price (Ws i) v)
    (hb : ∀ a b, ∃ C, ∀ᶠ i in l, (ps i).d a b ≤ C)
    [Finite X] (L : Layout S X) (t : X → K) :
    ∃ C, ∀ᶠ i in l, (ps i).val L t ≤ C := by
  cases isEmpty_or_nonempty X
  · have : t = 0 := funext isEmptyElim
    exact ⟨⊥, Eventually.of_forall fun i => by simp [this]⟩
  cases isEmpty_or_nonempty S
  · let x := Classical.arbitrary X
    have : t = (fun _ => t x) := funext fun _ => congrArg t (L.separate isEmptyElim)
    rw [this]
    exact ⟨_, Eventually.of_forall fun i => ((ps i).val_const L _).le⟩
  let s := insert (Classical.arbitrary S) L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  obtain ⟨b,hb'⟩ := (Set.finite_range (fun x => logBot (v (t x)))).bddAbove
  obtain ⟨C,hC⟩ := eventually_width_le l ps hb hs
  refine ⟨b + ↑(C * Real.log (Nat.card X)), ?_⟩
  filter_upwards [hC] with i hi
  exact ((ps i).val_le_of_entry_le hs (by simp [s]) (fun x => hb' ⟨x,rfl⟩)).trans
    (add_le_add le_rfl (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hi
      (Real.log_nonneg (by exact_mod_cast Nat.card_pos)))))

private lemma hasLim {Y : Type*} [TopologicalSpace Y] [Nonempty Y]
    {s : Set Y} (hs : IsCompact s)
    {u : Ultrafilter I} {f : I → Y} (h : ∀ᶠ i in u, f i ∈ s) :
    Tendsto f u (𝓝 (limUnder u f)) := by
  obtain ⟨a, _, ha⟩ := hs.ultrafilter_le_nhds (u.map f) (le_principal_iff.mpr h)
  exact tendsto_nhds_limUnder ⟨a,ha⟩

theorem compact {Ws : I → Finset S → ℝ} (u : Ultrafilter I)
    (ps : ∀ i, Price (Ws i) v)
    (hb : ∀ a b, ∃ C, ∀ᶠ i in u, (ps i).d a b ≤ C) :
    ∃ W, ∃ p : Price W v,
      (∀ {X : Type} [Finite X] (L : Layout S X) (t : X → K),
        Tendsto (fun i => (ps i).val L t) u (𝓝 (p.val L t))) ∧
      (∀ a b, Tendsto (fun i => (ps i).d a b) u (𝓝 (p.d a b))) ∧
      (∀ s : Finset S, s.Nonempty → Tendsto (fun i => Ws i s) u (𝓝 (W s))) := by

  let w s := limUnder u (fun i => Ws i s)
  have hw (s : Finset S) (hs : s.Nonempty) :
      Tendsto (fun i => Ws i s) u (𝓝 (w s)) := by
    obtain ⟨_,hh⟩ := eventually_width_le u ps hb hs
    exact hasLim isCompact_Icc (hh.mono fun i hi => ⟨(ps i).width_nonneg _ hs,hi⟩)
  have hn (s : Finset S) (hs : s.Nonempty) : 0 ≤ w s :=
    ge_of_tendsto (hw s hs) (.of_forall fun i => (ps i).width_nonneg _ hs)
  let f {X : Type} [Finite X] (L : Layout S X) (t : X → K) :=
    limUnder u (fun i => (ps i).val L t)
  have hf {X : Type} [Finite X] (L : Layout S X) (t : X → K) :
      Tendsto (fun i => (ps i).val L t) u (𝓝 (f L t)) := by
    obtain ⟨_,hh⟩ := eventually_val_le u ps hb L t
    exact hasLim isCompact_Icc (hh.mono fun _ hi => ⟨bot_le,hi⟩)
  have m : Model (F := fun _ : I => K) u (fun _ => id) := by constructor <;> simp
  refine ⟨w,{
    toFlexPrice := m.flexPrice (w := fun _ => v) (fun _ => .of_forall fun _ => rfl)
      (fun i => (ps i).toFlexPrice) f hf
    width_nonneg := hn
    width_singleton a := tendsto_nhds_unique_of_eventuallyEq (hw _ (by simp))
      tendsto_const_nhds (.of_forall fun i => (ps i).width_singleton a)
    direct := ?_
  },hf,fun a b => hw _ (by simp),hw⟩
  intro X J _ _ s L t hs hL ht
  exact tendsto_nhds_unique_of_eventuallyEq (hf L _)
    (tendsto_soft (hn s hs) (hw s hs)
      (.of_forall fun i => (ps i).width_nonneg s hs) (fun j => hf L (t j)))
    (.of_forall fun i => (ps i).direct hs hL ht)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
