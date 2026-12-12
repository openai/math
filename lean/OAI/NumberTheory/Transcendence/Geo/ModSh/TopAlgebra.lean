module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.Generates
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Multi
public import OAI.NumberTheory.Transcendence.Geo.QC.Free

/-!
# Regularity and algebraic operations

For ringed spaces, regularity API including testing on generators.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.ModSh

open Filter Topology
open scoped TensorProduct

variable {X : Type} [TopologicalSpace X] {x : X} {U : Set X} {R : RingSh (TopSite X)}
  {M : ModSh R} {N : ModSh R} {P : ModSh R}
  {ι : Type*} [Finite ι]

lemma regAt_pi_iff {L : ι → ModSh R} {v : (pi L).Raw} :
    (pi L).RegAt x v ↔ ∀ i, (L i).RegAt x (fun y ↦ v y i) := by
  refine ⟨fun h i ↦ (proj L i).regAt h, fun h ↦ ?_⟩
  obtain ⟨V, hs, ho, hx⟩ := mem_nhds_iff.mp (eventually_all.mpr fun i ↦ (h i).eventually)
  exact ⟨⟨V, ho⟩, hx, fun i ↦ Sheets.RegOn.good (fun _ hy ↦ hs hy i)⟩

lemma regAt_pi {L : ι → ModSh R} {s : ∀ i, (L i).Raw} (h : ∀ i, (L i).RegAt x (s i)) :
    (pi L).RegAt x (fun y i ↦ s i y) :=
  regAt_pi_iff.mpr h

lemma regOn_pi_iff {L : ι → ModSh R} {v : (pi L).Raw} :
    (pi L).RegOn U v ↔ ∀ i, (L i).RegOn U (fun y ↦ v y i) :=
  ⟨fun h i ↦ (proj L i).regOn h,
   fun h _ hx ↦ regAt_pi_iff.mpr (fun i ↦ h i hx)⟩

lemma regAt_prod_sheets {A : X → Type*} {B : X → Type*}
    {a : TopSheets A} {b : TopSheets B} {s : ∀ x, A x × B x} :
    (a.prod b).RegAt x s ↔ a.RegAt x (fun y ↦ (s y).1) ∧ b.RegAt x (fun y ↦ (s y).2) :=
  ⟨fun h ↦ ⟨(a.map_fst b).regAt h, (a.map_snd b).regAt h⟩, by
   have m : a.Map₂ b (a.prod b) (fun _ ↦ Prod.mk) := fun _ _ _ h k ↦ ⟨h, k⟩
   exact fun h ↦ m.regAt h.1 h.2⟩

lemma regAt_prod_iff {s : (M.prod N).Raw} :
    (M.prod N).RegAt x s ↔ M.RegAt x (fun y ↦ (s y).1) ∧ N.RegAt x (fun y ↦ (s y).2) :=
  regAt_prod_sheets

lemma regOn_prod_iff {s : (M.prod N).Raw} :
    (M.prod N).RegOn U s ↔ M.RegOn U (fun y ↦ (s y).1) ∧ N.RegOn U (fun y ↦ (s y).2) :=
  ⟨fun h ↦ ⟨(M.fst N).regOn h, (M.snd N).regOn h⟩,
   fun h _ hx ↦ regAt_prod_iff.mpr ⟨h.1 hx, h.2 hx⟩⟩

variable {s : M.Raw} {t : N.Raw}

lemma Pairing.regAt (b : M.Pairing N P) (hs : M.RegAt x s) (ht : N.RegAt x t) :
    P.RegAt x (fun y ↦ b y (s y) (t y)) :=
  b.good.regAt hs ht

lemma Pairing.regOn (b : M.Pairing N P) (hs : M.RegOn U s) (ht : N.RegOn U t) :
    P.RegOn U (fun y ↦ b y (s y) (t y)) :=
  b.good.regOn hs ht

lemma regAt_tmul (hs : M.RegAt x s) (ht : N.RegAt x t) :
    (M.tensor N).RegAt x (fun y ↦ s y ⊗ₜ[R y] t y) :=
  (M.tmul N).regAt hs ht

lemma regOn_tmul (hs : M.RegOn U s) (ht : N.RegOn U t) :
    (M.tensor N).RegOn U (fun y ↦ s y ⊗ₜ[R y] t y) :=
  (M.tmul N).regOn hs ht

lemma Multi.regAt {L : ι → ModSh R} (f : Multi L M) {v : ∀ i, (L i).Raw}
    (hv : ∀ i, (L i).RegAt x (v i)) :
    M.RegAt x (fun y ↦ f y (fun i ↦ v i y)) :=
  f.good.regAt (regAt_pi hv)

lemma Multi.regOn {L : ι → ModSh R} (f : Multi L M) {v : ∀ i, (L i).Raw}
    (hv : ∀ i, (L i).RegOn U (v i)) :
    M.RegOn U (fun y ↦ f y (fun i ↦ v i y)) :=
  fun _ hx ↦ f.regAt fun i ↦ hv i hx

lemma Alt.regAt (f : M.Alt N ι) {v : ι → M.Raw} (hv : ∀ i, M.RegAt x (v i)) :
    N.RegAt x (fun y ↦ f y (fun i ↦ v i y)) :=
  f.toMulti.regAt hv

lemma Alt.regOn (f : M.Alt N ι) {v : ι → M.Raw} (hv : ∀ i, M.RegOn U (v i)) :
    N.RegOn U (fun y ↦ f y (fun i ↦ v i y)) :=
  f.toMulti.regOn hv

namespace Generates

variable {A : X → Type*} [∀ x, Nonempty (A x)] {a : TopSheets A}
  {g : ∀ x, A x → M x} (hg : Generates M a g)
include hg

/-- Test regularity of a linear operation at one point on generators. -/
lemma apply_regAt (N : ModSh R) (u : ∀ y, M y →ₗ[R y] N y)
    (h : ∀ v, a.RegAt x v → N.RegAt x (fun y ↦ u y (g y (v y))))
    (hs : M.RegAt x s) :
    N.RegAt x (fun y ↦ u y (s y)) := by
  refine regAt_apply_of_span hs ((hg.span x).ge Submodule.mem_top) ?_
  rintro _ ⟨w, rfl⟩
  obtain ⟨v, hv, rfl⟩ := a.exists_regAt w
  exact ⟨_, hg.good.regAt hv, rfl, h v hv⟩

lemma homRegOn_iff (N : ModSh R) (u : ∀ y, M y →ₗ[R y] N y) :
    M.HomRegOn N U u ↔ ∀ x ∈ U, ∀ v, a.RegAt x v → N.RegAt x (fun y ↦ u y (g y (v y))) :=
  ⟨fun h _ hx _ hv ↦ h hx (hg.good.regAt hv),
   fun h x hx _ ↦ hg.apply_regAt N u (h x hx)⟩

lemma homRegAt_iff (N : ModSh R) (u : ∀ y, M y →ₗ[R y] N y) :
    M.HomRegAt N x u ↔
      ∀ᶠ z in 𝓝 x, ∀ v, a.RegAt z v → N.RegAt z (fun y ↦ u y (g y (v y))) :=
  ⟨fun h ↦ Filter.Eventually.mono h fun _ hu _ hv ↦ hu (hg.good.regAt hv),
   fun h ↦ h.mono fun _ hu _ ↦ hg.apply_regAt N u hu⟩

lemma apply₂_regAt {B : X → Type*} [∀ x, Nonempty (B x)] {b : TopSheets B}
    {k : ∀ x, B x → N x} (hk : Generates N b k)
    (P : ModSh R) (u : ∀ y, M y →ₗ[R y] N y →ₗ[R y] P y)
    (h : ∀ v w, a.RegAt x v → b.RegAt x w →
      P.RegAt x (fun y ↦ u y (g y (v y)) (k y (w y))))
    (hs : M.RegAt x s) (ht : N.RegAt x t) :
    P.RegAt x (fun y ↦ u y (s y) (t y)) :=
  hk.apply_regAt P (fun y ↦ u y (s y)) (fun w hw ↦
    hg.apply_regAt P (fun y ↦ (u y).flip (k y (w y))) (fun v hv ↦ h v w hv hw) hs) ht

end Generates

lemma tensor_apply_regAt (P : ModSh R) (u : ∀ y, M y ⊗[R y] N y →ₗ[R y] P y)
    (h : ∀ s t, M.RegAt x s → N.RegAt x t → P.RegAt x (fun y ↦ u y (s y ⊗ₜ[R y] t y)))
    {v : (M.tensor N).Raw} (hv : (M.tensor N).RegAt x v) :
    P.RegAt x (fun y ↦ u y (v y)) :=
  (Generates.tmul M N).apply_regAt P u (fun _ hw ↦
    h _ _ (regAt_prod_sheets.mp hw).1 (regAt_prod_sheets.mp hw).2) hv

lemma HomRegOn.tensor {L : ModSh R} {f : ∀ y, M y →ₗ[R y] P y} {g : ∀ y, N y →ₗ[R y] L y}
    (hf : M.HomRegOn P U f) (hg : N.HomRegOn L U g) :
    (M.tensor N).HomRegOn (P.tensor L) U (fun y ↦ TensorProduct.map (f y) (g y)) :=
  fun _ hx _ ↦ tensor_apply_regAt _ _ fun _ _ hs ht ↦ by
    simp only [TensorProduct.map_tmul]
    exact regAt_tmul (hf hx hs) (hg hx ht)

lemma HomRegAt.tensor {L : ModSh R} {f : ∀ y, M y →ₗ[R y] P y} {g : ∀ y, N y →ₗ[R y] L y}
    (hf : M.HomRegAt P x f) (hg : N.HomRegAt L x g) :
    (M.tensor N).HomRegAt (P.tensor L) x (fun y ↦ TensorProduct.map (f y) (g y)) :=
  (Filter.Eventually.and hf hg).mono fun _ h _ ↦ tensor_apply_regAt _ _ fun _ _ hs ht ↦ by
    simp only [TensorProduct.map_tmul]
    exact regAt_tmul (h.1 hs) (h.2 ht)

end OAI.NumberTheory.Transcendence.ModSh
