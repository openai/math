module

public import OAI.NumberTheory.Langlands.RS.PacketFactor
public import OAI.NumberTheory.Langlands.RS.RestrictedAnalytic
import OAI.NumberTheory.Langlands.MGL.Topology

/-! Building a realization from a restricted-product functional. -/

public section

open Filter Topology Function

namespace OAI.NumberTheory.Langlands.RS

variable {F : Type} [Field F] [NumberField F]
  {V : Place F → Type} {α : Type} {l : Filter α}

@[expose]
def Admits (b x : ∀ v, V v) : Prop := ∀ᶠ v in cofinite, x v = b v

variable {b x y : ∀ v, V v}

lemma Admits.refl (x : ∀ v, V v) : Admits x x := .of_forall (fun _ => rfl)

lemma Admits.congr (h : ∀ᶠ v in cofinite, x v = y v) : Admits b x ↔ Admits b y :=
  ⟨fun hx => (h.and hx).mono (fun _ ⟨he, h'⟩ => he.symm.trans h'),
   fun hy => (h.and hy).mono (fun _ ⟨he, h'⟩ => he.trans h')⟩

lemma admits_update [DecidableEq (Place F)] (v : Place F) (w : V v) :
    Admits b (update x v w) ↔ Admits b x :=
  Admits.congr ((eventually_cofinite_ne v).mono (fun _ h => update_of_ne h _ _))

private lemma uniform_cofinite {ι : Type} {p : α → ι → Prop}
    (h : ∀ᶠ x in l ×ˢ cofinite, p x.1 x.2) (he : ∀ i, ∀ᶠ a in l, p a i) :
    ∀ᶠ a in l, ∀ i, p a i := by
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.mp h
  have h' : ∀ᶠ a in l, ∀ i ∈ tᶜ, p a i :=
    (eventually_all_finite ht).mpr (fun i _ => he i)
  filter_upwards [hs, h'] with a ha ha' i
  by_cases hi : i ∈ t
  · exact hst (a := (a, i)) ⟨ha, hi⟩
  · exact ha' i hi

namespace Family

variable {n : ℕ} {A : Family n F} {b x : A.Vec}

open MGL

structure ContinuousAct (A : Family n F) : Prop where
  continuous (v) : Continuous (fun p : MGL n v.Comp × (A v).V => (A v).act p.1 p.2)
  discrete (v) : DiscreteTopology (A (.finite v)).V

lemma act_one (x : A.Vec) : A.act 1 x = x :=
  funext fun v => by simp [act]

lemma act_mul (g h) (x : A.Vec) : A.act (g*h) x = A.act g (A.act h x) :=
  funext fun v => by simp [act]

lemma act_update [DecidableEq (Place F)] (g) (x : A.Vec) (v y) :
    A.act g (update x v y) = update (A.act g x) v ((A v).act (eval v g) y) := by
  funext w
  by_cases h : w = v
  · subst w; simp [act]
  · rw [update_of_ne h, act, update_of_ne h]
    rfl

lemma IsVacuum.admits_act (hb : A.IsVacuum b) (g) :
    Admits b (A.act g x) ↔ Admits b x := by
  refine ⟨fun h => ?_, hb.eventually_act g⟩
  have hn := hb.eventually_act g⁻¹ h
  rwa [← act_mul, inv_mul_cancel, act_one] at hn

lemma ContinuousAct.varies (hc : A.ContinuousAct)
    (hb : A.IsVacuum b) (hx : Admits b x)
    {X : α → A.Vec} (hX : Varies X l x)
    {G : α → MGL n (Adele F)} {g} (hg : Tendsto G l (𝓝 g)) :
    Varies (fun a => A.act (G a) (X a)) l (A.act g x) := by
  have h (v) : Tendsto (fun a => A.act (G a) (X a) v) l (𝓝 (A.act g x v)) := by
    have hg' := ((continuous_eval v).tendsto g).comp hg
    have huv := hg'.prodMk_nhds (hX.atPlace v)
    have hw := ((hc.continuous v).tendsto _).comp huv
    exact hw
  refine ⟨h, ?_⟩
  suffices h' : ∀ᶠ a in l, ∀ v : Place F, (∃ w, v = .finite w) →
      A.act (G a) (X a) v = A.act g x v from
    h'.mono (fun _ ha => funext (fun v => ha _ ⟨v, rfl⟩))
  apply uniform_cofinite
  · filter_upwards [tendsto_fst.eventually hX.fixed, eventually_maxK_prod hg,
        tendsto_snd.eventually hb, tendsto_snd.eventually hx,
        tendsto_snd.eventually (eventually_maxK g)]
    rintro ⟨a, v⟩ ha hag hv he hg' ⟨w, hw⟩
    change v = _ at hw
    subst v
    have ha' : X a (.finite w) = x (.finite w) := congrFun ha w
    simp only [act, ha', he, hv _ hag, hv _ hg']
  · intro v
    cases v with
    | infinite => simp
    | finite w =>
      have := hc.discrete w
      exact (h (.finite w)).eventually
        (show ∀ᶠ y in 𝓝 (A.act g x (.finite w)), _ → y = A.act g x (.finite w)
         by simp [nhds_discrete])

/-- Promote a functional on the fibers to a realization on restricted tuples. -/
theorem ContinuousAct.realize (hc : A.ContinuousAct)
    (hb : A.IsVacuum b) {j : A.Vec → ℂ} (hj : IsForm j) :
    ∃ r : Realization A, r.Restricted b ∧
      ∀ x, Admits b x → ∀ g, r x g = j (A.act g x) := by
  classical
  let f x g := if Admits b x then j (A.act g x) else 0
  refine ⟨{ toFun := f
            equivariant := fun x g h => by simp [f, act_mul, hb.admits_act]
            add := ?_
            smul := ?_
            continuous_update := ?_ }, ?_, fun x hx g => ite_eq_left hx⟩
  · intro _ x v y z g
    obtain ⟨L, hL⟩ := hj.linear v (A.act g x)
    simp only [f, admits_update, act_update, hL, map_add]
    split <;> simp
  · intro _ x v c y g
    obtain ⟨L, hL⟩ := hj.linear v (A.act g x)
    simp only [f, admits_update, act_update, hL, map_smul]
    split <;> simp
  · intro _ x v
    simp only [f, admits_update]
    split
    · rename_i hx
      rw [continuous_iff_continuousAt]
      intro p
      have := hc.discrete
      exact hj.tendsto (hc.varies hb ((admits_update ..).mpr hx)
        (.update x v continuous_fst.continuousAt) continuous_snd.continuousAt)
    · exact continuous_const
  · intro x g hn
    by_contra hx
    exact hn (ite_eq_right hx)

end Family

lemma IsFamily.comp [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    [∀ v, TopologicalSpace (V v)]
    {U : Place F → Type} [∀ v, AddCommGroup (U v)] [∀ v, Module ℂ (U v)]
    [∀ v, TopologicalSpace (U v)]
    {M : Type} {f : M → (∀ v, V v) → ℂ} (hf : IsFamily f)
    (T : ∀ v, U v →L[ℂ] V v) :
    IsFamily (fun m x => f m (fun v => T v (x v))) where
  form m := (hf.form m).comp (fun v => (T v).toLinearMap) (fun _ => (T _).continuous)
  bounded a b := by
    refine hf.bounded_varies (.map (x := gather a b) ?_ _ (fun v => (T v).continuous))
    refine ⟨?_, .of_forall fun _ => rfl⟩
    rintro (v | v)
    · exact tendsto_const_nhds
    · exact (continuous_apply v).tendsto _

open MGL

lemma Family.ContinuousAct.bound {n : ℕ} {A : Family n F}
    (hc : A.ContinuousAct) {b : A.Vec} (hb : A.IsVacuum b)
    {M : Type} {f : M → A.Vec → ℂ} (hf : IsFamily f)
    [DecidableEq (Place F)] (x : A.Vec) (hx : Admits b x) (v) (y : (A v).V)
    (K : Set (MGL n (Adele F))) (hK : IsCompact K) :
    ∃ C : ℝ, ∀ᶠ y' in 𝓝 y, ∀ k ∈ K, ∀ m, ‖f m (A.act k (update x v y'))‖ ≤ C := by
  refine hK.induction_on (p := fun K => ∃ C : ℝ, ∀ᶠ y' in 𝓝 y,
    ∀ k ∈ K, ∀ m, ‖f m (A.act k (update x v y'))‖ ≤ C) ?_ ?_ ?_ ?_
  · exact ⟨0, by simp⟩
  · rintro s t hst ⟨C, hC⟩
    exact ⟨C, hC.mono (fun _ h k hk => h k (hst hk))⟩
  · rintro s t ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨max C D, ?_⟩
    filter_upwards [hC, hD] with y' h₁ h₂ k hk m
    rcases hk with hk|hk
    · exact le_max_of_le_left (h₁ k hk m)
    · exact le_max_of_le_right (h₂ k hk m)
  · intro k _
    have := hc.discrete
    obtain ⟨C, hC⟩ := hf.bounded_varies
      (hc.varies hb ((admits_update ..).mpr hx)
        (.update x v (tendsto_fst (f := 𝓝 y) (g := 𝓝 k))) tendsto_snd)
    obtain ⟨s, hs, t, ht, h⟩ := mem_prod_iff.mp hC
    refine ⟨t, mem_nhdsWithin_of_mem_nhds ht, C, ?_⟩
    filter_upwards [hs] with y' hy k hk
    exact h (a := (y', k)) ⟨hy, hk⟩

end OAI.NumberTheory.Langlands.RS
