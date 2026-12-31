module

public import OAI.NumberTheory.Langlands.GField.Restrict
public import Mathlib.Topology.Sets.Closeds
import OAI.NumberTheory.Langlands.LFieldCountable

/-! Finite-level clopen colors. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GField

open TopologicalSpace Filter

lemma proj_separate {x y : AbsGal ℚ} (h : x ≠ y) :
    ∃ F : GField, F.proj x ≠ F.proj y := by
  by_contra! hn
  apply h
  ext z
  obtain ⟨F,z,rfl⟩ := exists_emb z
  rw [← emb_proj, ← emb_proj, hn]

variable {X : Type*} [TopologicalSpace X]

/-- Uniform separation on a compact set. -/
lemma eventually_proj_ne {f g : X → AbsGal ℚ} (hf : Continuous f) (hg : Continuous g)
    {s : Set X} (hs : IsCompact s) (h : ∀ x ∈ s, f x ≠ g x) :
    ∀ᶠ F : GField in atTop, ∀ x ∈ s, F.proj (f x) ≠ F.proj (g x) := by
  let W (F : GField) := {x | F.proj (f x) ≠ F.proj (g x)}
  have hm : Monotone W := by
    intro F K e x hx he
    apply hx
    rw [← res_proj e, ← res_proj e, he]
  have ho (F : GField) : IsOpen (W F) :=
    isOpen_ne_fun (F.continuous_proj.comp hf) (F.continuous_proj.comp hg)
  obtain ⟨F,hF⟩ := hs.elim_directed_cover W ho
    (fun x hx => Set.mem_iUnion.mpr (proj_separate (h x hx))) hm.directed_le
  exact eventually_atTop.mpr ⟨F,fun _ e _ hx => hm e (hF hx)⟩

@[expose] def rgb (F : GField) (s : Set F.G) : Clopens (AbsGal ℚ) :=
  ⟨F.proj ⁻¹' s, (isClopen_discrete s).preimage F.continuous_proj⟩

@[simp] lemma mem_rgb {F : GField} {s : Set F.G} {x : AbsGal ℚ} :
    x ∈ F.rgb s ↔ F.proj x ∈ s := Iff.rfl

lemma rgb_res {F K : GField} (e : F ≤ K) (s : Set F.G) :
    K.rgb (res e ⁻¹' s) = F.rgb s := by
  ext x
  simp

lemma eventually_proj_clopen [CompactSpace X] {f : X → AbsGal ℚ} (hf : Continuous f)
    (hi : Function.Injective f) (U : Clopens X) :
    ∀ᶠ F : GField in atTop, ∃ s : Set F.G, ∀ x, F.proj (f x) ∈ s ↔ x ∈ U := by
  have hc : IsCompact ((U : Set X) ×ˢ (U : Set X)ᶜ) :=
    U.isClosed.isCompact.prod U.isOpen.isClosed_compl.isCompact
  filter_upwards [eventually_proj_ne (hf.comp continuous_fst) (hf.comp continuous_snd)
    hc (fun _ h e => h.2 ((hi e) ▸ h.1))] with F hF
  refine ⟨(F.proj ∘ f) '' (U : Set X), fun x => ⟨?_, fun hx => ⟨x,hx,rfl⟩⟩⟩
  rintro ⟨y,hy,e⟩
  by_contra hn
  exact hF (y,x) ⟨hy,hn⟩ e

lemma eventually_rgb (U : Clopens (AbsGal ℚ)) :
    ∀ᶠ F : GField in atTop, ∃ s, F.rgb s = U := by
  filter_upwards [eventually_proj_clopen continuous_id Function.injective_id U]
    with F ⟨s,hs⟩
  refine ⟨s,?_⟩
  ext x
  exact hs x

end OAI.NumberTheory.Langlands.GField
