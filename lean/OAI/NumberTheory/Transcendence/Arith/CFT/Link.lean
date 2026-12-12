module

public import OAI.NumberTheory.Transcendence.Arith.CFT.BaseChange
public import OAI.NumberTheory.Transcendence.Arith.CFT.Dual
public import OAI.NumberTheory.Transcendence.Arith.Local.Pointed
import OAI.NumberTheory.Transcendence.Arith.Adele.Ideal
import OAI.NumberTheory.Transcendence.Arith.CFT.HeckeExt

/-!
# Class field theory: pairs of elements

We express the global Artin map on elements via its graph (`Link`).
We transport homomorphisms to profinite commutative groups (`Compatible`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Place Local

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]

/-- `Link g x` if `x` maps to the class of `g` under the global Artin map. -/
def Link (g : GK K) (x : Idele K) : Prop :=
  ∀ ⦃χ ψ⦄, Match χ ψ → χ g = ψ x

lemma Link.one : Link (K := K) 1 1 := by simp [Link]

lemma Link.diag (x : (↥K)ˣ) : Link 1 (Idele.diag x) := by simp [Link]

lemma Link.mul {g g' : GK K} {x x'} (h : Link g x) (h' : Link g' x') :
    Link (g * g') (x * x') := by
  intro χ ψ hm; rw [map_mul, map_mul, h hm, h' hm]

lemma Link.inv {g : GK K} {x} (h : Link g x) : Link g⁻¹ x⁻¹ := by
  intro χ ψ hm; rw [map_inv, map_inv, h hm]

lemma Link.pull {i : K →+* L} {σ} {g : GK L} {x} (h : Link g x) (hi : GalLift σ i) :
    Link (hi.pull g) (Idele.normMap i x) :=
  fun _ _ hm => h (hm.pull hi)

lemma Link.normMap {g : GK L} {x} (h : Link g x) (hi : K ≤ L) :
    Link (Subgroup.inclusion (GK_antitone hi) g) (Idele.normMap (inc hi) x) :=
  fun _ _ hm => h (hm.baseChange hi)

section
variable [Reciprocity]

lemma link_iff {g : GK K} {x} : Link g x ↔ ∀ χ : GalChar K, χ g = χ.hecke x :=
  ⟨fun h χ => h χ.match_hecke, fun h χ _ hm => (match_iff ..).mp hm ▸ h χ⟩

lemma exists_link_left (x : Idele K) : ∃ g, Link g x := by
  simp_rw [link_iff]
  exact simultaneous (A := GalChar K) (fun χ => Char.orderOf_pos χ) (.id _)
    ⟨_,isCompact_univ,fun g => ⟨g, trivial, fun _ => rfl⟩⟩
    ((Hecke.eval x).comp heckeHom)
    (fun χ h => (show χ = 1 from Char.ext h).symm ▸ map_one _)

lemma exists_link_right (g : GK K) : ∃ x, Link g x := by
  suffices ∃ x, ∀ χ : GalChar K, χ.hecke x = χ g by
    exact this.imp fun _ h => link_iff.mpr fun χ => (h χ).symm
  refine simultaneous (A := GalChar K) (fun χ => Char.orderOf_pos χ) (Hecke.toCharHom.comp heckeHom)
    ?_ (Char.eval g) (fun χ h => ?_)
  · obtain ⟨s,hs,hs'⟩ := Idele.compact_reps K
    refine ⟨s,hs,fun x => ?_⟩
    obtain ⟨y,hy,hy'⟩ := hs' x
    refine ⟨y,hy,fun χ => ?_⟩
    have : χ.hecke (x / y) = 1 := hy' _ χ.hecke.isOpen_ker χ.hecke.le_ker_diag
    rw [map_div, div_eq_one_iff_eq (χ.hecke.ne_zero _)] at this
    exact this.symm
  · rw [GalChar.injective_hecke ((Hecke.ext h).trans GalChar.hecke_one.symm), map_one]

end

variable {A : Type*} [CommGroup A] [TopologicalSpace A]

/-- Correspondence of homomorphisms to profinite commutative groups. -/
def Compatible (F : GK K →ₜ* A) (f : Idele K →ₜ* A) : Prop :=
  ∀ ⦃g x⦄, Link g x → F g = f x

namespace Compatible

variable {F F' : GK K →ₜ* A} {f f' : Idele K →ₜ* A}

lemma diag (h : Compatible F f) (x) : f (Idele.diag x) = 1 := by
  rw [← h (Link.diag x), map_one]

variable [Reciprocity]

lemma unique_left (h : Compatible F f) (h' : Compatible F' f) : F = F' := by
  ext g
  obtain ⟨x,hx⟩ := exists_link_right g
  exact (h hx).trans (h' hx).symm

lemma unique_right (h : Compatible F f) (h' : Compatible F f') : f = f' := by
  ext x
  obtain ⟨g,hg⟩ := exists_link_left x
  exact (h hg).symm.trans (h' hg)

lemma range (h : Compatible F f) : F.range = f.range := by
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    obtain ⟨x,hx⟩ := exists_link_right g
    exact ⟨x,(h hx).symm⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨g,hg⟩ := exists_link_left x
    exact ⟨g,h hg⟩

end Compatible

def Char.heckeComp (χ : Char A) (f : Idele K →ₜ* A) (hf : ∀ x, f (Idele.diag x) = 1) :
    Hecke K := ⟨χ.comp f.toMonoidHom f.continuous, by
      intro x
      change χ (f (Idele.diag x)) = 1
      rw [hf, map_one]⟩

lemma Compatible.char [Reciprocity] {F : GK K →ₜ* A} {f : Idele K →ₜ* A}
    (h : Compatible F f) (χ : Char A) :
    Match (χ.comp F.toMonoidHom F.continuous) (χ.heckeComp f h.diag) := by
  apply (match_iff ..).mpr
  refine Hecke.ext fun x => ?_
  obtain ⟨g,hg⟩ := exists_link_left x
  rw [← hg (GalChar.match_hecke _)]
  exact congrArg χ (h hg)

variable [IsTopologicalGroup A] [CompactSpace A] [TotallyDisconnectedSpace A]

lemma Char.continuous_of_chars {X : Type*} [TopologicalSpace X]
    {f : X → A} (h : ∀ χ : Char A, Continuous fun x => χ (f x)) :
    Continuous f := by
  let e (a : A) (χ : Char A) := χ a
  have he : Continuous e := continuous_pi (fun χ => χ.continuous)
  exact (he.isClosedEmbedding (fun _ _ h => eq_of_chars (congrFun h))).isInducing.continuous_iff.mpr
    (continuous_pi h)

lemma Char.exists_of_chars {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    {f : X → A} (h : ∀ χ : Char A, ∃ ψ : Char X, ∀ x, χ (f x) = ψ x) :
    ∃ F : X →ₜ* A, (F : X → A) = f := by
  choose ψ hψ using h
  exact ⟨{ toFun := f
           map_one' := eq_of_chars (by simp [hψ])
           map_mul' := fun x y => eq_of_chars (by simp [hψ])
           continuous_toFun := continuous_of_chars (by simpa only [hψ] using fun χ => (ψ χ).continuous) },
         rfl⟩

variable [Reciprocity]

lemma exists_compatible_right (F : GK K →ₜ* A) : ∃ f, Compatible F f := by
  choose g hg using exists_link_left (K := K)
  obtain ⟨f,hf⟩ := Char.exists_of_chars (f := F ∘ g) (fun χ =>
    ⟨(GalChar.hecke (χ.comp F.toMonoidHom F.continuous)).toChar,
      fun x => hg x (GalChar.match_hecke (χ.comp F.toMonoidHom F.continuous))⟩)
  refine ⟨f, fun s x hl => ?_⟩
  rw [hf]
  exact Char.eq_of_chars fun χ =>
    let hm := GalChar.match_hecke (χ.comp F.toMonoidHom F.continuous)
    (hl hm).trans (hg x hm).symm

lemma exists_compatible_left [Existence] (f : Idele K →ₜ* A)
    (hf : ∀ x, f (Idele.diag x) = 1) : ∃ F, Compatible F f := by
  choose x hx using exists_link_right (K := K)
  obtain ⟨F,hF⟩ := Char.exists_of_chars (f := f ∘ x) (fun χ =>
    ⟨_,fun g => (hx g (χ.heckeComp f hf).match_galois).symm⟩)
  refine ⟨F, fun g y hl => ?_⟩
  rw [hF]
  exact Char.eq_of_chars fun χ =>
    let hm := (χ.heckeComp f hf).match_galois
    (hx g hm).symm.trans (hl hm)

omit [Reciprocity] in
lemma Char.le_of_image {S T : Subgroup A}
    (hT : IsClosed (T : Set A))
    (h : ∀ χ : Char A, χ '' (S : Set A) ⊆ χ '' (T : Set A)) :
    S ≤ T := by
  intro a ha
  refine mem_of_chars hT fun χ hk => ?_
  obtain ⟨b,hb,he⟩ := h χ ⟨_,ha,rfl⟩
  exact he.symm.trans (hk hb)

namespace Compatible

variable {F : GK K →ₜ* A} {f : Idele K →ₜ* A}
    (h : Compatible F f) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
include h

lemma inertiaAt_map :
    (inertiaAt K ι).map F =
      (fin (finPlace K ι)).subgroup.map (f.toMonoidHom.comp (Idele.single _)) := by
  have hs (χ : Char A) :
      χ '' (((inertiaAt K ι).map F : Subgroup A) : Set A) =
      χ '' (((fin (finPlace K ι)).subgroup.map (f.toMonoidHom.comp (Idele.single _))) : Set A) := by
    simp only [inertiaAt, Subgroup.coe_map, Set.image_image]
    exact ((h.char χ).localInfo ι).ramification
  refine le_antisymm (Char.le_of_image ?_ fun χ => (hs χ).le) (Char.le_of_image ?_ fun χ => (hs χ).ge)
  · exact (((fin _).isCompact_subgroup (by simp)).image
      (f.continuous.comp (Idele.continuous_single _))).isClosed
  · exact ((isClosed_inertiaAt K ι).isCompact.image F.continuous).isClosed

lemma decompAt_map :
    (decompAt K ι).map F =
      (f.toMonoidHom.comp (Idele.single (fin (finPlace K ι)))).range.topologicalClosure := by
  have hs (χ : Char A) :
      χ '' (((decompAt K ι).map F : Subgroup A) : Set A) =
      χ '' ((f.toMonoidHom.comp (Idele.single (fin (finPlace K ι)))).range : Set A) := by
    simp only [decompAt, Subgroup.coe_map, MonoidHom.coe_range, ← Set.range_comp]
    exact ((h.char χ).localInfo ι).decomposition
  have hc := ((isClosed_decompAt K ι).isCompact.image F.continuous).isClosed
  exact le_antisymm
    (Char.le_of_image isClosed_closure fun χ => (hs χ).le.trans (Set.image_mono subset_closure))
    (Subgroup.topologicalClosure_minimal _ (Char.le_of_image hc fun χ => (hs χ).ge) hc)

lemma inertiaGroup_map (v : FinPlace K) :
    (inertiaGroup v).map F =
      (fin v).subgroup.map (f.toMonoidHom.comp (Idele.single _)) := by
  have hh := h.inertiaAt_map (pointAt v)
  rw [finPlace_pointAt] at hh
  exact hh

lemma decompGroup_map (v : FinPlace K) :
    (decompGroup v).map F =
      (f.toMonoidHom.comp (Idele.single (fin v))).range.topologicalClosure := by
  have hh := h.decompAt_map (pointAt v)
  rw [finPlace_pointAt] at hh
  exact hh

lemma frobenius {g : GK K} (hg : IsGeoFrobK K ι g⁻¹)
    (hu : ∀ x ∈ (fin (finPlace K ι)).subgroup, f (Idele.single _ x) = 1)
    {x} (hx : (finPlace K ι).ord x = 1) :
    F g = f (Idele.single _ x) := by
  apply Char.eq_of_chars
  intro χ
  have hv : (χ.heckeComp f h.diag).Unramified (finPlace K ι) := by
    intro y hy
    change χ (f (Idele.single _ y)) = _
    rw [hu y hy, map_one]
  exact ((h.char χ).euler ι hv hg).symm.trans
    (by simpa only [hx,zpow_one] using! (hv.component_eq x).symm)

end Compatible
end OAI.NumberTheory.Transcendence.Arith.CFT
