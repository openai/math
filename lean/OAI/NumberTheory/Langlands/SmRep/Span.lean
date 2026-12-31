module

public import OAI.NumberTheory.Langlands.SmRep.Exact

/-!
# Generating subrepresentations
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {π σ τ ν : SmRep G}

namespace Sub

variable {S T : π.Sub}

lemma mem_iSup_of_directed {ι : Sort*} [Nonempty ι] (A : ι → π.Sub)
    (h : Directed (· ≤ ·) A) (x : π) : x ∈ ⨆ i, A i ↔ ∃ i, x ∈ A i := by
  rw [← mem_toSubmodule, toSubmodule_iSup, Submodule.mem_iSup_of_directed _ h]
  rfl

lemma mem_sSup_of_directed {c : Set π.Sub} (hne : c.Nonempty)
    (h : DirectedOn (· ≤ ·) c) (x : π) : x ∈ sSup c ↔ ∃ S ∈ c, x ∈ S := by
  have := hne.coe_sort
  rw [sSup_eq_iSup', mem_iSup_of_directed _ h.directed_val]
  simp

lemma disjoint_iff : Disjoint S T ↔ ∀ x ∈ S, x ∈ T → x = 0 := by
  rw [_root_.disjoint_iff, ← le_bot_iff, le_def]
  simp

lemma exists_maximal_avoiding (s : Set π) (S : π.Sub) (h : ∀ x ∈ s, x ∉ S) :
    ∃ T, S ≤ T ∧ Maximal (fun T => ∀ x ∈ s, x ∉ T) T := by
  refine zorn_le_nonempty₀ {T | ∀ x ∈ s, x ∉ T} ?_ S h
  intro c hc hd y hy
  refine ⟨sSup c, ?_, fun _ hz => le_sSup hz⟩
  intro x hx hm
  obtain ⟨_,hw,hx'⟩ := (mem_sSup_of_directed ⟨y,hy⟩ hd.directedOn x).mp hm
  exact hc hw x hx hx'

variable {f : π.Hom σ}

lemma map_mono (f : π.Hom σ) : Monotone (fun S => map S f) :=
  (gc_map_comap f).monotone_l

lemma comap_mono (f : π.Hom σ) : Monotone (fun T => comap T f) :=
  (gc_map_comap f).monotone_u

lemma map_le_iff {U : σ.Sub} : S.map f ≤ U ↔ ∀ x ∈ S, f x ∈ U :=
  map_le_iff_le_comap.trans ⟨fun h _ hx => h hx, fun h _ hx => h _ hx⟩

@[simp] lemma map_bot (f : π.Hom σ) : (⊥ : π.Sub).map f = ⊥ := (gc_map_comap f).l_bot

lemma map_sup (S T : π.Sub) (f : π.Hom σ) : (S ⊔ T).map f = S.map f ⊔ T.map f :=
  (gc_map_comap f).l_sup

lemma map_iSup {ι : Sort*} (S : ι → π.Sub) (f : π.Hom σ) :
    (⨆ i, S i).map f = ⨆ i, (S i).map f :=
  (gc_map_comap f).l_iSup

@[simp] lemma comap_top (f : π.Hom σ) : (⊤ : σ.Sub).comap f = ⊤ := (gc_map_comap f).u_top

lemma map_top (f : π.Hom σ) : (⊤ : π.Sub).map f = f.range := by
  ext x; simp [mem_map, Hom.mem_range]

@[simp] lemma comap_bot (f : π.Hom σ) : (⊥ : σ.Sub).comap f = f.ker := rfl

lemma comap_map (S : π.Sub) (f : π.Hom σ) :
    (S.map f).comap f = S ⊔ f.ker :=
  toSubmodule_injective ( Submodule.comap_map_eq f.toLinearMap S.toSubmodule)

lemma map_comap (T : σ.Sub) (f : π.Hom σ) :
    (T.comap f).map f = f.range ⊓ T :=
  toSubmodule_injective ( Submodule.map_comap_eq f.toLinearMap T.toSubmodule)

lemma comap_map_of_injective (S : π.Sub) (hf : Function.Injective f) :
    (S.map f).comap f = S := by
  rw [comap_map, f.ker_eq_bot.mpr hf, sup_bot_eq]

lemma map_comap_of_surjective (T : σ.Sub) (hf : Function.Surjective f) :
    (T.comap f).map f = T := by
  rw [map_comap, f.range_eq_top.mpr hf, top_inf_eq]

lemma map_injective (hf : Function.Injective f) :
    Function.Injective (fun S => map S f) :=
  Function.LeftInverse.injective (g := (comap · f)) (fun S => S.comap_map_of_injective hf)

lemma comap_injective (hf : Function.Surjective f) :
    Function.Injective (fun T => comap T f) :=
  Function.LeftInverse.injective (g := (map · f)) (fun T => T.map_comap_of_surjective hf)

lemma map_comp (S : π.Sub) (g : σ.Hom τ) (f : π.Hom σ) :
    S.map (g.comp f) = (S.map f).map g := by
  apply le_antisymm
  · exact map_le_iff.mpr fun _ hx => ⟨_, ⟨_,hx,rfl⟩,rfl⟩
  · exact map_le_iff.mpr (by rintro _ ⟨x,hx,rfl⟩; exact ⟨x,hx,rfl⟩)

lemma comap_comp (T : τ.Sub) (g : σ.Hom τ) (f : π.Hom σ) :
    T.comap (g.comp f) = (T.comap g).comap f := rfl

end Sub

lemma Hom.range_comp (g : σ.Hom τ) (f : π.Hom σ) :
    (g.comp f).range = f.range.map g := by
  rw [← Sub.map_top, Sub.map_comp, Sub.map_top]

lemma Hom.ker_comp (g : σ.Hom τ) (f : π.Hom σ) :
    (g.comp f).ker = g.ker.comap f := rfl

variable (π) in
lemma gc_span : GaloisConnection π.span (fun S => (S : Set π)) := fun _ _ => span_le

lemma span_mono (π : SmRep G) : Monotone π.span := π.gc_span.monotone_l

lemma span_union (π : SmRep G) (s t : Set π) : π.span (s ∪ t) = π.span s ⊔ π.span t :=
  π.gc_span.l_sup

lemma span_iUnion (π : SmRep G) {ι : Sort*} (s : ι → Set π) :
    π.span (⋃ i, s i) = ⨆ i, π.span (s i) :=
  π.gc_span.l_iSup

@[simp] lemma span_empty (π : SmRep G) : π.span ∅ = ⊥ := π.gc_span.l_bot

@[simp] lemma span_coe (S : π.Sub) : π.span S = S :=
  le_antisymm (span_le.mpr le_rfl) (π.subset_span)

lemma map_span (s : Set π) (f : π.Hom σ) : (π.span s).map f = σ.span (f '' s) := by
  apply eq_of_forall_ge_iff
  intro T
  rw [Sub.map_le_iff_le_comap, span_le, span_le, Set.image_subset_iff]
  rfl

lemma Hom.ext_of_span {s : Set π} (hs : π.span s = ⊤) (f g : π.Hom σ)
    (he : ∀ x ∈ s, f x = g x) : f = g := by
  rw [← sub_eq_zero, ← Hom.ker_eq_top, ← top_le_iff, ← hs, span_le]
  exact fun x hx => sub_eq_zero.mpr (he x hx)

/-- Induction on expressions as finite sums of translates. -/
lemma span_induction {s : Set π} {P : π → Prop}
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (z : ℂ) x, P x → P (z • x))
    (base : ∀ x ∈ s, ∀ g, P (π.ρ g x)) {x : π} (hx : x ∈ π.span s) : P x := by
  change x ∈ Submodule.span ℂ _ at hx
  exact Submodule.span_induction (p := fun x _ => P x)
    (by rintro _ ⟨g,x,hx,rfl⟩; exact base x hx g)
    zero (fun x y _ _ => add x y) (fun z x _ => smul z x) hx

lemma exists_sum_of_mem_span {s : Set π} {x : π} (hx : x ∈ π.span s) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (g : ι → G) (y : ι → π),
      (∀ i, y i ∈ s) ∧ ∑ i, c i • π.ρ (g i) (y i) = x := by
  let v (p : G × π) := π.ρ p.1 p.2
  have hm : x ∈ Submodule.span ℂ (v '' (Prod.snd ⁻¹' s)) := by
    refine Submodule.span_mono ?_ hx
    rintro _ ⟨g,y,hy,rfl⟩
    exact ⟨(g,y),hy,rfl⟩
  obtain ⟨t,ht,c,hc⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).mp hm
  exact ⟨_,inferInstance,c,fun i => i.val.1,fun i => i.val.2,fun i => ht i.property,hc⟩

lemma exists_sum_of_mem_span_singleton {x y : π} (hx : x ∈ π.span {y}) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (g : ι → G),
      ∑ i, c i • π.ρ (g i) y = x := by
  obtain ⟨_,_,c,g,z,hz,h⟩ := exists_sum_of_mem_span hx
  simp only [Set.mem_singleton_iff] at hz
  exact ⟨_,inferInstance,c,g,by simpa only [hz] using h⟩

end OAI.NumberTheory.Langlands.SmRep
