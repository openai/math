module

public import OAI.NumberTheory.Langlands.GM.Flame
public import OAI.NumberTheory.Langlands.GM.Crest
public import OAI.NumberTheory.Langlands.GM.WordCoeff

/-!
# Flame detection in cyclic span
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

variable {a b : (Matrix ι ι ℂ)ˣ} {θ φ : Whirl G}


structure Meets (G A' : Subgroup Aˣ) : Prop where
  le_crest : A' ≤ crest G
  hit : ∀ g ∈ G, ∃ a ∈ A', g * a⁻¹ ∈ idComp ℂ G

def stabil (w : Weight G) : Subgroup Aˣ where
  carrier := {g | ∃ θ : Whirl G, Steady g θ ∧ θ w = w}
  one_mem' := ⟨_, ⟨Twirl.one G, fun _ => rfl⟩, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨θ,ht,e⟩ ⟨φ,hf,f⟩
    exact ⟨_, ht.mul hf, by rw [AddEquiv.trans_apply, f, e]⟩
  inv_mem' := by
    rintro _ ⟨θ,ht,e⟩
    exact ⟨_,ht.inv, θ.injective ((θ.apply_symm_apply w).trans e.symm)⟩

namespace Shape
open LAG
variable {s : Shape ι J} {v : J → ℂ} {U : Submodule ℂ (J → ℂ)} {w μ : Weight G}

lemma reg_play (s : Shape ι J) (v) : Regular ℂ (fun g => s.play g v) :=
  regular_pi fun i => regular_finset_sum fun j _ =>
    ((regular_matrix_iff.mp s.regular_act) i j).mul regular_const

lemma Flame.cap (c : Crown G) (hv : s.Flame w v) (ha : a ∈ idComp ℂ G)
    (hh : high w ≤ high μ) (hu : s.slice μ v ∈ U) : s.slice μ (s.play a v) ∈ U := by
  let S := U.comap ((s.slice μ).comp ((mulVecBilin ℂ ℂ).flip v))
  refine zClosure_minimal ?_ ((zClosed_submodule ℂ S).preimage s.regular_act)
    (c.diadem.cell_dense c.toPlaced ha)
  rintro _ ⟨l,hl,t,u,hu',rfl⟩
  change s.slice μ (s.play (l * torPoint t * u) v) ∈ U
  rw [play_mul,hv.up u hu',play_mul,hv.node.tor,map_smul,map_smul,hv.node.down_slice hl hh]
  exact U.smul_mem _ hu

lemma Flame.span_cap (c : Crown G) (hv : s.Flame w v) (hh : high w ≤ high μ)
    (hu : s.slice μ v ∈ U) :
    s.span (idComp ℂ G) {v} ≤ U.comap (s.slice μ) :=
  span_le (by rintro g hg _ rfl; exact hv.cap c hg hh hu)

lemma embers_stable (w : Weight G) {B : Subgroup Aˣ} (hle : B ≤ stabil w) :
    s.Stable B (s.embers w) := by
  intro g hg v hv
  obtain ⟨θ,ht,e⟩ := hle hg
  exact mem_embers.mpr (e ▸ (mem_embers.mp hv).rotate ht)

lemma embers_span (c : Crown G) {B : Subgroup Aˣ} (h : Meets G B)
    (hle : U ≤ s.embers w) (hs : s.Stable (B ⊓ stabil w) U) :
    s.span G U ⊓ s.embers w ≤ U := by
  suffices s.span G U ≤ U.comap (s.slice w) by
    intro v hv
    have : s.slice w v ∈ U := this hv.1
    rwa [(mem_embers.mp hv.2).node.slice_eq] at this
  refine span_le (fun g hg v hv => ?_)
  change s.slice w (s.play g v) ∈ U
  obtain ⟨a,ha,hg'⟩ := h.hit g hg
  obtain ⟨θ,ht⟩ := steady_of_peak c.diadem (h.le_crest ha).1 (h.le_crest ha).2
  have va := (mem_embers.mp (hle hv)).rotate ht
  rw [← inv_mul_cancel_right g a, play_mul]
  apply va.cap c hg' (ht.height w).le
  by_cases e : θ w = w
  · rw [e] at va
    rw [va.node.slice_eq]
    exact hs a ⟨ha,θ,ht,e⟩ v hv
  rw [va.node.slice_ne e]
  exact U.zero_mem
