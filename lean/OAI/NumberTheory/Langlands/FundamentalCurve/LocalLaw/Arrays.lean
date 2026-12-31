module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Atlas
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Ultra

/-!
# Compactness for global configurations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology

variable {T Y : Type} {I J K : Type}

namespace Arrays

/-- Global possibility: all finite restrictions. -/
def Valid (A : Arrays T Y) (s : I → T) (e : I → I → Y) : Prop :=
  ∀ ⦃J : Type⦄ [Finite J] (f : J ↪ I), A.possible (s ∘ f) (fun i j => e (f i) (f j))

variable {A : Arrays T Y}
variable {s : I → T} {v : I → I → Y}

lemma Valid.restrict (h : A.Valid s v) (f : J ↪ I) :
    A.Valid (s ∘ f) (fun i j => v (f i) (f j)) :=
  fun _ _ g => h (g.trans f)

variable [Add T] [TopologicalSpace Y]

namespace Good

lemma finite [Finite I] (h : A.Good) : A.Valid s v ↔ A.possible s v :=
  ⟨fun hv => hv (.refl I), fun hv _ _ f => h.restrict hv f (fun _ => rfl) (by intro; intros; rfl)⟩

lemma translate_valid (h : A.Good) (hv : A.Valid s v) (t : T) :
    A.Valid (fun i => t + s i) v :=
  fun _ _ f => h.translate (hv f) t

lemma nonempty (h : A.Good) [Nonempty T] : Nonempty Y :=
  let ⟨v, _⟩ := h.exists_array (fun _ : Unit => Classical.ofNonempty)
  ⟨v () ()⟩

/-- A global limit, from improving finite approximations. -/
lemma valid_of_limit (h : A.Good) (w : Finset I → I → I → Y)
    (hw : ∀ a : Finset I, A.possible (fun i : ↥a => s i) (fun i j => w a i j))
    (hv : Tendsto w (finUltra I) (𝓝 v)) : A.Valid s v := by
  intro J _ f
  have ht : Tendsto (fun a i j => w a (f i) (f j)) (finUltra I)
      (𝓝 fun i j => v (f i) (f j)) := tendsto_pi_nhds.mpr fun i =>
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hv _) _
  apply (h.closed _).mem_of_tendsto ht
  filter_upwards [eventually_all.mpr fun i => mem_finUltra (f i)] with a ha
  let g : J ↪ a := ⟨fun i => ⟨f i, ha i⟩, fun _ _ e => f.injective (congrArg Subtype.val e)⟩
  exact h.restrict (hw a) g (fun _ => rfl) (fun _ _ _ => rfl)

lemma valid_closed (h : A.Good) (s : I → T) : IsClosed {v | A.Valid s v} := by
  unfold Valid
  simp only [ofPred_forall]
  refine isClosed_iInter fun J => isClosed_iInter fun _ => isClosed_iInter fun f => ?_
  exact (h.closed _).preimage (f := fun (v : I → I → Y) i j => v (f i) (f j)) (by fun_prop)

private lemma local_glue [Nonempty Y] (h : A.Good) (z : K → T)
    (f : I ↪ K) (g : J ↪ K) (hd : (range f ∩ range g).Subsingleton)
    (hv : A.Valid (z ∘ f) v) {w} (hw : A.Valid (z ∘ g) w) (a : Finset K) :
    ∃ e : K → K → Y, A.possible (fun i : ↥a => z i) (fun i j => e i j) ∧
      (∀ i j, i ≠ j → f i ∈ a → f j ∈ a → e (f i) (f j) = v i j) ∧
      (∀ i j, i ≠ j → g i ∈ a → g j ∈ a → e (g i) (g j) = w i j) := by
  classical
  let f' : {i // f i ∈ a} ↪ a := ⟨fun i => ⟨f i, i.property⟩, fun _ _ h =>
    Subtype.ext (f.injective (congrArg Subtype.val h))⟩
  let g' : {i // g i ∈ a} ↪ a := ⟨fun i => ⟨g i, i.property⟩, fun _ _ h =>
    Subtype.ext (g.injective (congrArg Subtype.val h))⟩
  have := Finite.of_injective _ f'.injective
  have := Finite.of_injective _ g'.injective
  have hd' : (range f' ∩ range g').Subsingleton := by
    have m : range f' ∩ range g' ⊆ Subtype.val ⁻¹' (range f ∩ range g) := by
      rintro x ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      exact ⟨⟨_, congrArg Subtype.val hi⟩, ⟨_, congrArg Subtype.val hj⟩⟩
    exact fun _ hx _ hy => Subtype.ext (hd (m hx) (m hy))
  obtain ⟨e, he, he₁, he₂⟩ := h.glue
    (hv ⟨_, Subtype.val_injective⟩) (hw ⟨_, Subtype.val_injective⟩)
    f' g' hd' (fun i => z i) (fun _ => rfl) (fun _ => rfl)
  refine ⟨fun i j => if h : i ∈ a ∧ j ∈ a then e ⟨i, h.1⟩ ⟨j, h.2⟩ else Classical.ofNonempty, ?_, ?_, ?_⟩
  · simpa using he
  · intro i j hij hi hj
    beta_reduce
    rw [dite_eq_left (And.intro hi hj)]
    exact he₁ ⟨i,hi⟩ ⟨j,hj⟩ (fun q => hij (congrArg Subtype.val q))
  · intro i j hij hi hj
    beta_reduce
    rw [dite_eq_left (And.intro hi hj)]
    exact he₂ ⟨i,hi⟩ ⟨j,hj⟩ (fun q => hij (congrArg Subtype.val q))

variable [Nonempty T] [CompactSpace Y] [T2Space Y]

lemma global_glue (h : A.Good) {t : J → T}
    (hv : A.Valid s v) {w} (hw : A.Valid t w)
    (f : I ↪ K) (g : J ↪ K) (hd : (range f ∩ range g).Subsingleton)
    (z : K → T) (hf : ∀ i, z (f i) = s i) (hg : ∀ i, z (g i) = t i) :
    ∃ e, A.Valid z e ∧ Restricts e f v ∧ Restricts e g w := by
  obtain rfl : z ∘ f = s := funext hf
  obtain rfl : z ∘ g = t := funext hg
  have := h.nonempty
  choose w hw hw₁ hw₂ using h.local_glue z f g hd hv hw
  obtain ⟨e, he⟩ := ultra_exists (finUltra K) w
  refine ⟨e, h.valid_of_limit w hw he, ?_, ?_⟩
  · intro i j hij
    apply tendsto_nhds_unique_of_eventuallyEq
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp he _) _) tendsto_const_nhds
    filter_upwards [mem_finUltra (f i), mem_finUltra (f j)] with a hi hj using hw₁ a i j hij hi hj
  · intro i j hij
    apply tendsto_nhds_unique_of_eventuallyEq
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp he _) _) tendsto_const_nhds
    filter_upwards [mem_finUltra (g i), mem_finUltra (g j)] with a hi hj using hw₂ a i j hij hi hj

lemma extend_valid (h : A.Good) (hv : A.Valid s v) (f : I ↪ K)
    (z : K → T) (hf : ∀ i, z (f i) = s i) :
    ∃ e, A.Valid z e ∧ Restricts e f v := by
  obtain ⟨w, hw⟩ := h.exists_array (Empty.elim : Empty → T)
  let g : Empty ↪ K := ⟨Empty.elim, fun i => i.elim⟩
  have hd : (range f ∩ range g).Subsingleton :=
    fun _ hx => hx.2.elim fun i => i.elim
  obtain ⟨e, he, he', -⟩ := h.global_glue hv (h.finite.mpr hw) f g hd z hf (fun i => i.elim)
  exact ⟨e, he, he'⟩

lemma exists_valid (h : A.Good) (z : K → T) : ∃ e, A.Valid z e := by
  obtain ⟨w, hw⟩ := h.exists_array (Empty.elim : Empty → T)
  obtain ⟨e, he, -⟩ := h.extend_valid (h.finite.mpr hw)
    (⟨Empty.elim, fun i => i.elim⟩) z (fun i => i.elim)
  exact ⟨e, he⟩

lemma sum_glue (h : A.Good) (hv : A.Valid s v) {t : J → T} {w} (hw : A.Valid t w) :
    ∃ e, A.Valid (Sum.elim s t) e ∧ Restricts e Sum.inl v ∧ Restricts e Sum.inr w :=
  h.global_glue hv hw (.inl) (.inr) (by rintro _ ⟨⟨i,rfl⟩,⟨j,h⟩⟩; cases h)
    (Sum.elim s t) (fun _ => rfl) (fun _ => rfl)

end Good
end Arrays

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
