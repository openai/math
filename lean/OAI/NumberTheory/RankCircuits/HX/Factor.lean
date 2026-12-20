/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Image

/-!
# Isomorphisms, monos and epis
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

namespace Hom

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y Z : C.Obj}

open Obj

def Injective (f : X ⟶ₕ Y) : Prop :=
  ∀ ⦃s⦄ ⦃x x' : X.El s⦄, f x = f x' → x = x'

def Surjective (f : X ⟶ₕ Y) : Prop :=
  ∀ ⦃s⦄ (y : Y.El s), ∃ x, f x = y

def Bijective (f : X ⟶ₕ Y) : Prop := f.Injective ∧ f.Surjective

variable {f : X ⟶ₕ Y}

theorem ker_eq_bot_iff : f.ker = ⊥ ↔ f.Injective := by
  constructor
  · intro h s x x' e
    rw [← sub_eq_zero, ← Sub.mem_bot, ← h]
    simp [e]
  · intro h
    apply le_antisymm _ bot_le
    intro s x hx; rw [Sub.mem_bot]
    exact h (by simpa using hx)

theorem range_eq_top_iff : f.range = ⊤ ↔ f.Surjective := by
  rw [eq_top_iff]
  exact ⟨fun h _ _ => mem_range.mp (h Sub.mem_top),
    fun h _ _ _ => mem_range.mpr (h _)⟩

theorem injective_iff_top :
    f.Injective ↔ ∀ ⦃x x' : X.El ⊤⦄, f x = f x' → x = x' := by
  refine ⟨fun h _ _ => fun e => h e,fun h => ker_eq_bot_iff.mp ?_⟩
  ext
  simp
  exact ⟨fun e => h (by simpa),by rintro rfl; simp⟩

theorem injective_iff :
    f.Injective ↔ ∀ x : X.El ⊤, f x = 0 → x = 0 := by
  rw [← ker_eq_bot_iff]
  rw [← le_bot_iff, Sub.le_iff]
  simp

theorem surjective_iff : f.Surjective ↔ ∀ y : Y.El ⊤, ∃ x, f x = y := by
  rw [← range_eq_top_iff, eq_top_iff, Sub.le_iff]
  simp [hx_mem]

theorem Injective.ker (h : f.Injective) : f.ker = ⊥ := ker_eq_bot_iff.mpr h
theorem Surjective.range (h : f.Surjective) : f.range = ⊤ := range_eq_top_iff.mpr h

theorem Injective.eq_iff (h : f.Injective) {x x' : X.El s} :
    f x = f x' ↔ x = x' := ⟨fun e => h e,by rintro rfl; rfl⟩

theorem Injective.preimage_image (h : f.Injective) (U : X.Sub) :
    f.preimage (f.image U) = U := by rw [Hom.preimage_image,h.ker,bot_sup_eq]

theorem Surjective.image_preimage (h : f.Surjective) (V : Y.Sub) :
    f.image (f.preimage V) = V := by rw [Hom.image_preimage,h.range,top_inf_eq]

theorem Injective.apply_mem_image (h : f.Injective) {U : X.Sub} {x : X.El s} :
    f x ∈ₕ f.image U ↔ x ∈ₕ U := by rw [← mem_preimage,h.preimage_image]

theorem Injective.dim_image (h : f.Injective) (U : X.Sub) :
    (f.image U).dim = U.dim := by simpa [h.ker] using f.dim_inf_ker_add_image U

theorem Injective.rank (h : f.Injective) : f.rank = X.dim := h.dim_image ⊤
theorem Surjective.rank (h : f.Surjective) : f.rank = Y.dim := by simp [Hom.rank,h.range]

theorem injective_iff_dim_le_rank : f.Injective ↔ X.dim ≤ f.rank := by
  refine ⟨fun h => h.rank.ge, fun h => ker_eq_bot_iff.mp (Sub.dim_eq_zero.mp ?_)⟩
  unfold rank at h
  linarith [f.dim_ker_add_range, f.ker.dim_nonneg]

theorem surjective_iff_dim_le_rank : f.Surjective ↔ Y.dim ≤ f.rank :=
  ⟨fun h => h.rank.ge,
    fun h => range_eq_top_iff.mp (Sub.eq_of_le_of_dim_ge le_top h)⟩

theorem Injective.bijective (h : f.Injective) (d : Y.dim ≤ X.dim) : f.Bijective :=
  ⟨h,surjective_iff_dim_le_rank.mpr (by rwa [h.rank])⟩

theorem Surjective.bijective (h : f.Surjective) (d : X.dim ≤ Y.dim) : f.Bijective :=
  ⟨injective_iff_dim_le_rank.mpr (by rwa [h.rank]),h⟩

theorem Bijective.dim_eq (h : f.Bijective) : X.dim = Y.dim := h.1.rank.symm.trans h.2.rank

theorem Injective.comp {g : Y ⟶ₕ Z} (hg : g.Injective) (hf : f.Injective) :
    (g.comp f).Injective := by intro s x y; simp [hg.eq_iff,hf.eq_iff]

theorem Surjective.comp {g : Y ⟶ₕ Z} (hg : g.Surjective) (hf : f.Surjective) :
    (g.comp f).Surjective := by
  intro s z
  obtain ⟨y,rfl⟩ := hg z
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨x,by simp⟩

theorem Bijective.comp {g : Y ⟶ₕ Z} (hg : g.Bijective) (hf : f.Bijective) :
    (g.comp f).Bijective := ⟨hg.1.comp hf.1,hg.2.comp hf.2⟩

/-- Lift g through f. -/
def monoLift (f : X ⟶ₕ Y) (g : Z ⟶ₕ Y) (hf : f.Injective)
    (h : g.range ≤ f.range) : Z ⟶ₕ X where
  graph := f.graph.inv.after g.graph
  isGraph := by
    constructor
    · intro z
      simpa [hx_mem] using h (g.apply_mem_range z)
    · simp [hx_mem]
      exact fun _ _ _ a b => hf (a.trans b.symm)

/-- Descend g along f. -/
def epiDesc (f : X ⟶ₕ Y) (g : X ⟶ₕ Z) (hf : f.Surjective)
    (h : f.ker ≤ g.ker) : Y ⟶ₕ Z where
  graph := g.graph.after f.graph.inv
  isGraph := by
    constructor
    · intro y
      obtain ⟨x,rfl⟩ := hf y
      exact ⟨g x, Sub.mem_after.mpr ⟨x,by simp⟩⟩
    · intro y z z'
      simp [hx_mem]
      rintro x e rfl x' e' rfl
      rw [← sub_eq_zero, ← apply_sub, ← mem_ker]
      exact h (by simp [e,e'])

@[legal] theorem legal_monoLift : Legal (@monoLift G kx C) := by unfold monoLift; legal
@[legal] theorem legal_epiDesc : Legal (@epiDesc G kx C) := by unfold epiDesc; legal

@[simp] theorem monoLift_spec {g : Z ⟶ₕ Y} (hf h) (z : Z.El s) :
    f (f.monoLift g hf h z) = g z := by
  simpa [monoLift,hx_mem] using
    (pair_mem_graph.mpr (rfl : f.monoLift g hf h z = _))

@[simp] theorem epiDesc_spec {g : X ⟶ₕ Z} (hf h) (x : X.El s) :
    f.epiDesc g hf h (f x) = g x := by
  rw [← pair_mem_graph]
  exact Sub.mem_after.mpr ⟨x,by simp⟩

def inv (f : X ⟶ₕ Y) (h : f.Bijective) : Y ⟶ₕ X :=
  f.monoLift (id Y) h.1 (by rw [h.2.range]; exact le_top)

@[legal] theorem legal_inv : Legal (@inv G kx C) := by unfold inv; legal

@[simp] theorem apply_inv (h : f.Bijective) (y : Y.El s) :
    f (f.inv h y) = y := by simp [inv]

@[simp] theorem inv_apply (h : f.Bijective) (x : X.El s) :
    f.inv h (f x) = x := h.1 (by simp)

theorem bijective_of_inverse (g : Y ⟶ₕ X)
    (l : ∀ x : X.El ⊤, g (f x) = x)
    (r : ∀ y : Y.El ⊤, f (g y) = y) : f.Bijective := by
  constructor
  · rw [injective_iff_top]
    intro x x' h; rw [← l x,← l x',h]
  · exact surjective_iff.mpr (fun y => ⟨_, r y⟩)

@[simp] theorem inv_bijective (h : f.Bijective) : (f.inv h).Bijective :=
  bijective_of_inverse f (by simp) (by simp)

end Hom
end OAI.NumberTheory.RankCircuits.HX
