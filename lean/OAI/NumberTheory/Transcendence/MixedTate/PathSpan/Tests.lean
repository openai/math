module

public import OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Letters

/-!
# Test series and the depth filtration

In weight ≤ N the tests are
`(1−x₀)⁻¹ e₁ (1−x₁)⁻¹ ... eᵣ (1−xᵣ)⁻¹`,
where the vertices x are low-letter vectors, the edges e are arbitrary letter vectors,
and multiplication means concatenation (weights > N discarded).
We implement them as iterated applications of a nilpotent “prepend” operation.
The span for r < d is `layer d`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.PathSpan

open NumberField

abbrev Lo (J : Type) := J →₀ ℂ
abbrev High (F : Type) [Field F] (N : ℕ) := InfinitePlace F × Fin (N - 1)
abbrev Edge (F J : Type) [Field F] (N : ℕ) := Lo J × (High F N → ℂ)

variable {F J : Type} [Field F] {N : ℕ}

def coeff (a : Letter F J) : Edge F J N →ₗ[ℂ] ℂ :=
  match a with
  | .low j => Finsupp.lapply j ∘ₗ LinearMap.fst ..
  | .high v k => if h : k < N - 1 then
      LinearMap.proj (v, (⟨k,h⟩ : Fin (N-1))) ∘ₗ LinearMap.snd ..
    else 0

@[simp] lemma coeff_low (e : Edge F J N) (j : J) :
    coeff (.low j) e = e.1 j := rfl

lemma coeff_high (e : Edge F J N) (v : InfinitePlace F) {k : ℕ} (hk : k < N - 1) :
    coeff (.high v k) e = e.2 (v, ⟨k,hk⟩) := by simp [coeff, hk]

def pack (N : ℕ) (f : Letter F J → ℂ) (hf : {j | f (.low j) ≠ 0}.Finite) : Edge F J N :=
  (Finsupp.ofSupportFinite _ hf, fun i => f (.high i.1 i.2))

lemma coeff_pack {f : Letter F J → ℂ} {hf : {j | f (.low j) ≠ 0}.Finite}
    (a : Letter F J) (ha : a.wt ≤ N) : coeff a (pack N f hf) = f a := by
  cases a with
  | low => rfl
  | high v k =>
    rw [Letter.wt_high] at ha
    rw [coeff_high _ _ (by omega)]
    rfl

def light : Lo J →ₗ[ℂ] Edge F J N := LinearMap.inl ..

@[simp] lemma coeff_low_light (x : Lo J) (j : J) :
    coeff (.low j) (light (F := F) (N := N) x) = x j := rfl
@[simp] lemma coeff_high_light (x : Lo J) (v : InfinitePlace F) (k : ℕ) :
    coeff (.high v k) (light (N := N) x) = 0 := by rw [coeff]; split <;> rfl

lemma edge_ext (hN : 0 < N) {e f : Edge F J N}
    (h : ∀ a : Letter F J, a.wt ≤ N → coeff a e = coeff a f) : e = f := by
  apply Prod.ext
  · ext j
    exact h (.low j) hN
  · funext ⟨v,k⟩
    simpa only [coeff_high _ _ k.isLt] using h (.high v k) (by simp; omega)

abbrev Score (F J : Type) [Field F] := List (Letter F J) →₀ ℂ

variable [NumberField F]

lemma finite_coeff (e : Edge F J N) : {a | coeff a e ≠ 0}.Finite := by
  refine support_finite_of_low (N := N+1) e.1.hasFiniteSupport ?_
  intro a ha
  cases a with
  | low => simp
  | high v k =>
    rw [Letter.wt_high]
    rw [coeff] at ha
    split at ha
    · omega
    · exact (ha rfl).elim

def prependAux (e : Edge F J N) (s : Score F J) : Score F J :=
  Finsupp.ofSupportFinite
    (fun
      | [] => 0
      | a :: w => if a.wt + weight w ≤ N then coeff a e * s w else 0)
    (by
      have hs : {w | s w ≠ 0}.Finite := s.hasFiniteSupport
      refine (((finite_coeff e).prod hs).image fun p => p.1 :: p.2).subset ?_
      rintro (_|⟨a,w⟩) h
      · exact (h rfl).elim
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at h
      obtain ⟨_, h⟩ := h
      exact ⟨(a,w), mul_ne_zero_iff.mp h, rfl⟩)

def prepend : Edge F J N →ₗ[ℂ] Module.End ℂ (Score F J) := by
  refine LinearMap.mk₂ ℂ prependAux ?_ ?_ ?_ ?_
  all_goals
    intros
    ext (_|⟨a,w⟩)
    · simp [prependAux, Finsupp.ofSupportFinite_coe]
    simp only [prependAux, Finsupp.ofSupportFinite_coe, Finsupp.add_apply, Finsupp.smul_apply,
      map_add, map_smul, smul_eq_mul]
    split
    · simp [add_mul, mul_add, mul_assoc, mul_left_comm]
    · simp

@[simp] lemma prepend_nil (e : Edge F J N) (s : Score F J) : prepend e s [] = 0 := rfl
lemma prepend_cons (e : Edge F J N) (s : Score F J) (a w) :
    prepend e s (a :: w) = if a.wt + weight w ≤ N then coeff a e * s w else 0 := rfl

lemma prepend_nilp (e : Edge F J N) : prepend e ^ (N + 1) = 0 := by
  suffices H : ∀ (m : ℕ) (s : Score F J) w, ((prepend e ^ m) s) w ≠ 0 →
      m ≤ weight w ∧ (m ≠ 0 → weight w ≤ N) by
    apply LinearMap.ext
    intro s
    ext w
    change _ = 0
    by_contra h
    obtain ⟨h1,h2⟩ := H (N+1) s w h
    specialize h2 (by simp)
    omega
  intro m s w h
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply] at h
    cases w with
    | nil => exact (h rfl).elim
    | cons a w =>
      rw [prepend_cons] at h
      split at h
      · have := (ih w (mul_ne_zero_iff.mp h).2).1
        have := a.wt_pos
        rw [weight_cons]
        omega
      · exact (h rfl).elim

def lamp (N : ℕ) : Lo J →ₗ[ℂ] Module.End ℂ (Score F J) :=
  prepend ∘ₗ light (N := N)

def vertex (N : ℕ) (x : Lo J) : Module.End ℂ (Score F J) :=
  ∑ i ∈ Finset.range (N+1), lamp N x ^ i

lemma vertex_mul (x : Lo J) :
    vertex (F := F) N x * (1 - lamp N x) = 1 := by
  refine (geom_sum_mul_neg (lamp (F := F) N x) (N+1)).trans ?_
  have h : lamp (F := F) N x ^ (N+1) = 0 := prepend_nilp _
  rw [h]
  exact sub_zero (1 : Module.End ℂ (Score F J))

lemma mul_vertex (x : Lo J) :
    (1 - lamp N x) * vertex (F := F) N x = 1 := by
  refine (mul_neg_geom_sum (lamp (F := F) N x) (N+1)).trans ?_
  have h : lamp (F := F) N x ^ (N+1) = 0 := prepend_nilp _
  rw [h]
  exact sub_zero (1 : Module.End ℂ (Score F J))

@[simp] lemma vertex_zero :
    vertex (F := F) (J := J) N 0 = 1 := by
  have h := vertex_mul (F := F) (N := N) (0 : Lo J)
  rw [map_zero] at h
  erw [sub_zero (1 : Module.End ℂ (Score F J)), mul_one] at h
  exact h

private lemma resolvent {R} [Ring R] (a b p q : R)
    (h : (1-a) * p = 1) (g : q * (1-(a+b)) = 1) :
    q * (b * p) = q - p := by
  calc
    _ = q * (((1 - a) - (1-(a+b))) * p) := by rw [show ((1 - a) - (1-(a+b))) = b by abel]
    _ = _ := by rw [sub_mul, h, mul_sub, mul_one, ← mul_assoc, g, one_mul]

lemma vertex_lamp_vertex (x y : Lo J) :
    vertex (F := F) N (x+y) * (lamp N y * vertex N x) =
    vertex N (x+y) - vertex N x := by
  have h := vertex_mul (F := F) (N := N) (x+y)
  rw [map_add] at h
  exact resolvent (lamp (F := F) N x) _ _ _ (mul_vertex x) h

def test (x : Lo J) : List (Edge F J N × Lo J) → Score F J
  | [] => vertex N x (Finsupp.single [] 1)
  | (e,y) :: t => vertex N x (prepend e (test y t))

def layer (F J : Type) [Field F] [NumberField F] (N d : ℕ) : Submodule ℂ (Score F J) :=
  Submodule.span ℂ {s | ∃ x, ∃ t : List (Edge F J N × Lo J), t.length < d ∧ test x t = s}

variable {d : ℕ}

lemma layer_le {S : Submodule ℂ (Score F J)} :
    layer F J N d ≤ S ↔
    ∀ x, ∀ t : List (Edge F J N × Lo J), t.length < d → test x t ∈ S := by
  rw [layer, Submodule.span_le]
  constructor
  · exact fun h x t ht => h ⟨x,t,ht,rfl⟩
  · rintro h _ ⟨x,t,ht,rfl⟩
    exact h x t ht

lemma test_mem (x) (t : List (Edge F J N × Lo J)) (ht : t.length < d) :
    test x t ∈ layer F J N d := layer_le.mp le_rfl x t ht

lemma layer_mono : Monotone (layer F J N) := by
  intro i j hij
  exact layer_le.mpr fun x t ht => test_mem x t (ht.trans_le hij)

@[simp] lemma layer_zero : layer F J N 0 = ⊥ :=
  bot_unique (layer_le.mpr fun _ _ h => (Nat.not_lt_zero _ h).elim)

lemma vertex_prepend_mem (x : Lo J) (e : Edge F J N)
    {s} (hs : s ∈ layer F J N d) :
    vertex N x (prepend e s) ∈ layer F J N (d+1) := by
  suffices layer F J N d ≤ Submodule.comap
      (vertex N x ∘ₗ prepend e) (layer F J N (d+1)) from this hs
  refine layer_le.mpr fun y t ht => ?_
  change vertex N x (prepend e (test y t)) ∈ layer F J N (d+1)
  simpa [test] using test_mem x ((e,y) :: t) (Nat.succ_lt_succ ht)

lemma single_mem_layer (w : List (Letter F J)) (hw : weight w ≤ N) :
    Finsupp.single w 1 ∈ layer F J N (w.length + 1) := by
  classical
  induction w with
  | nil =>
    simpa [test] using test_mem 0 ([] : List (Edge F J N × Lo J)) (d := 1) (by simp)
  | cons a w ih =>
    rw [weight_cons] at hw
    let f : Letter F J → ℂ := fun b => if b = a then 1 else 0
    have hf : {j | f (.low j) ≠ 0}.Finite := by
      cases a with
      | low j => simp [f]
      | high => simp [f]
    have h := vertex_prepend_mem 0 (pack N f hf) (ih (by omega))
    rw [vertex_zero, Module.End.one_apply] at h
    suffices prepend (pack N f hf) (Finsupp.single w 1) =
        Finsupp.single (a :: w) 1 from this ▸ h
    ext (_|⟨b,v⟩)
    · simp
    rw [prepend_cons]
    by_cases hv : w = v
    · subst v
      split
      · rw [coeff_pack _ (by omega)]
        simp [Finsupp.single_apply, f, eq_comm]
      · have : a ≠ b := by rintro rfl; contradiction
        simp [this]
    · simp [hv]

lemma vertex_cont (x y : Lo J) (φ : Score F J →ₗ[ℂ] ℂ) (s : Score F J) :
    Continuous fun c : ℂ => φ (vertex N (x + c • y) s) := by
  simp only [vertex, LinearMap.sum_apply, map_sum]
  apply continuous_finsetSum
  intro i hi
  clear hi
  induction i generalizing s with
  | zero => simp [continuous_const]
  | succ i ih =>
    simp_rw [pow_succ, Module.End.mul_apply]
    have he (c : ℂ) : lamp N (x + c • y) s = lamp N x s + c • lamp N y s := by simp
    simp_rw [he, map_add, map_smul]
    simp_rw [map_add, map_smul] at ih
    exact (ih (lamp N x s)).add (continuous_id.smul (ih (lamp N y s)))

lemma diff_test (x y : Lo J) (t : List (Edge F J N × Lo J)) :
    vertex N (x+y) (lamp N y (test x t)) = test (x+y) t - test x t := by
  have h (s : Score F J) := DFunLike.congr_fun (vertex_lamp_vertex (N := N) x y) s
  cases t <;> rw [test, test] <;> exact h _

open Topology Filter

/-- Inserting a low edge in front with the new vertex equal to the old first vertex
does not increase the depth filtration: vary that first vertex along the edge. -/
lemma tangent_test_mem (x y : Lo J) (t : List (Edge F J N × Lo J)) (ht : t.length < d) :
    vertex N x (lamp N y (test x t)) ∈ layer F J N d := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp ?_
  intro φ hφ
  have kill (z : Lo J) : φ (test z t) = 0 :=
    (Submodule.mem_dualAnnihilator _).mp hφ _ (test_mem _ _ ht)
  let f (c : ℂ) := φ (vertex N (x + c • y) (lamp N y (test x t)))
  suffices f 0 = 0 by simpa [f]
  have hc : Continuous f := vertex_cont _ _ _ _
  refine tendsto_nhds_unique (hc.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with c (hne : c ≠ 0)
  have h := congrArg φ (diff_test x (c • y) t)
  rw [map_sub, kill, kill, sub_self, map_smul, LinearMap.smul_apply, map_smul, map_smul] at h
  exact ((smul_eq_zero.mp h).resolve_left hne).symm

end OAI.NumberTheory.Transcendence.MixedTate.PathSpan
