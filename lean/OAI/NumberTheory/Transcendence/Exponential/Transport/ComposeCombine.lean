module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.ComposeFusion

/-!
# Combining drives

Induces a combined paired drive from two inputs. Uses:
* a fusion operation to combine panels, gates, tiles
* box and excitation lemmas specific to the operation (sum or tensor).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport
open Matrix Groups MatrixApprox Filter
open scoped Kronecker


variable {K : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime] {ℓ : Nat.Primes}

variable {J₁ J₂ J Y : Type}
variable [DecidableEq J₁] [Fintype J₁] [DecidableEq J₂] [Fintype J₂]
variable [DecidableEq J] [Fintype J] [DecidableEq Y] [Fintype Y]

variable {R₁ : Pair K p J₁} {R₂ : Pair K p J₂} {R : Pair K p J}

variable {S : Scale ℓ}
variable {wt₁ : J₁ → ℕ} {wt₂ : J₂ → ℕ} {wt : J → ℕ}
variable {c₁ c₂ d₁ d₂ d : ℕ}
variable {cmd₁ cmd₂ : Type}
variable {ρ : qbar →+* ℂ_[p]}

namespace Fusion

lemma one_mem_box : S.Box wt c₁ (1 : GL J ℤ) := by
  suffices h : S.MatInBox wt c₁ 1 from ⟨h, h⟩
  intro i j
  by_cases he : i = j
  · rw [Matrix.one_apply, ite_eq_left he, Int.natAbs_one, he]
    exact Nat.mul_le_mul_right _ (pow_pos S.s_pos _)
  · simp [he]

/-- Combined menu budget. -/
def cost (c₁ c₂ : ℕ) := c₁ + c₂ + c₁ * c₂

variable (φ : Fusion R₁ R₂ R)

def BoxOp (wt₁ : J₁ → ℕ) (wt₂ : J₂ → ℕ) (wt : J → ℕ) : Prop :=
  ∀ {ℓ : Nat.Primes} {S : Scale ℓ} {c₁ c₂ g₁ g₂},
    S.Box wt₁ c₁ g₁ → S.Box wt₂ c₂ g₂ → S.Box wt (cost c₁ c₂) (φ.gl g₁ g₂)

def join (g₁ : cmd₁ → GL J₁ ℤ) (g₂ : cmd₂ → GL J₂ ℤ) :
    cmd₁ ⊕ cmd₂ → GL J ℤ :=
  Sum.elim (fun i => φ.gl (g₁ i) 1) (fun i => φ.gl 1 (g₂ i))

lemma word_join (g₁ : cmd₁ → GL J₁ ℤ) (g₂ : cmd₂ → GL J₂ ℤ)
    (w₁ : List cmd₁) (w₂ : List cmd₂) :
    (((w₁.map Sum.inl) ++ w₂.map Sum.inr).map (φ.join g₁ g₂)).prod =
      φ.gl (w₁.map g₁).prod (w₂.map g₂).prod := by
  induction w₁ with
  | nil =>
    induction w₂ with
    | nil => exact φ.gl_one.symm
    | cons i _ ih =>
      simp only [List.map_nil, List.nil_append, List.map_cons, List.prod_cons,
        List.prod_nil] at *
      rw [ih]
      change φ.gl 1 (g₂ i) * _ = _
      rw [← φ.gl_mul, one_mul]
  | cons i _ ih =>
    rw [List.map_cons, List.cons_append, List.map_cons, List.prod_cons, ih]
    change φ.gl (g₁ i) 1 * _ = _
    rw [← φ.gl_mul, one_mul, List.map_cons, List.prod_cons]

section Panel

variable {H₁ H₂ : Type}
variable [DecidableEq H₁] [DecidableEq H₂] [Fintype H₁] [Fintype H₂]

def panel (D₁ : Panel J₁ S H₁ cmd₁) (D₂ : Panel J₂ S H₂ cmd₂) :
    Panel J S (H₁ × H₂) (cmd₁ ⊕ cmd₂) where
  frame h := φ.gl (D₁.frame h.1) (D₂.frame h.2)
  g := φ.join D₁.g D₂.g
  move := Sum.elim (fun i => (D₁.move i).prodCongr (.refl _))
    (fun i => (Equiv.refl _).prodCongr (D₂.move i))

variable {D₁ : Panel J₁ S H₁ cmd₁} {D₂ : Panel J₂ S H₂ cmd₂}

omit [DecidableEq H₁] [DecidableEq H₂] in
lemma valid [Fintype cmd₁] [Fintype cmd₂] (hb : φ.BoxOp wt₁ wt₂ wt) {E₁ E₂}
    (h₁ : D₁.Valid wt₁ c₁ E₁) (h₂ : D₂.Valid wt₂ c₂ E₂) :
    (φ.panel D₁ D₂).Valid wt (cost c₁ c₂) (E₁ + E₂) where
  card := by
    rw [Fintype.card_prod, pow_add]
    exact Nat.mul_le_mul h₁.card h₂.card
  num := by
    rw [Fintype.card_sum]
    exact (Nat.add_le_add h₁.num h₂.num).trans (Nat.le_add_right ..)
  box
    | .inl i => hb (h₁.box i) one_mem_box
    | .inr i => hb one_mem_box (h₂.box i)
  inverse := by
    rintro (i | i)
    · obtain ⟨j, hj, hm⟩ := h₁.inverse i
      refine ⟨.inl j, ?_, ?_⟩
      · change φ.gl (D₁.g j) 1 = (φ.gl _ _)⁻¹
        rw [hj, ← φ.gl_inv, inv_one]
      · change (D₁.move j).prodCongr _ = _
        rw [hm]; rfl
    · obtain ⟨j, hj, hm⟩ := h₂.inverse i
      refine ⟨.inr j, ?_, ?_⟩
      · change φ.gl 1 (D₂.g j) = (φ.gl _ _)⁻¹
        rw [hj, ← φ.gl_inv, inv_one]
      · change Equiv.prodCongr _ (D₂.move j) = _
        rw [hm]; rfl
  compat := by
    rintro (i | i) ⟨x,y⟩
    · change φ.gl (D₁.frame (D₁.move i x)) (D₂.frame y) = igl _ (φ.gl _ _) * φ.gl _ _
      rw [φ.igl_gl, ← φ.gl_mul, h₁.compat, map_one, one_mul]
    · change φ.gl (D₁.frame x) (D₂.frame (D₂.move i y)) = igl _ (φ.gl _ _) * φ.gl _ _
      rw [φ.igl_gl, ← φ.gl_mul, h₂.compat, map_one, one_mul]

open Amplify

def gates (A₁ : Gates S H₁ Y cmd₁) (A₂ : Gates S H₂ Y cmd₂) :
    Gates S (H₁ × H₂) Y (cmd₁ ⊕ cmd₂) :=
  Sum.elim (gate (.refl _) ∘ A₁) (gate (.prodComm ..) ∘ A₂)

variable {v : View R Y} {ε : ℝ} {δ σ : GK K}
variable {A₁ : Gates S H₁ Y cmd₁} {A₂ : Gates S H₂ Y cmd₂}

lemma refOK (h₁ : RefOK (φ.pull v) D₁ ε A₁)
    (h₂ : RefOK (φ.flip.pull v) D₂ ε A₂) :
    RefOK v (φ.panel D₁ D₂) ε (gates A₁ A₂) where
  height
    | .inl i => (height _ _).trans (h₁.height i)
    | .inr i => (height _ _).trans (h₂.height i)
  near := by
    rintro (i|i)
    · simp only [gates, Sum.elim_inl, Function.comp_apply]
      rw [map_gate, ← φ.gate_ideal (.refl _) _ D₁ _ i _ rfl (fun _ => rfl)]
      exact Amplify.near _ (h₁.near i)
    · simp only [gates, Sum.elim_inr, Function.comp_apply]
      rw [map_gate, ← φ.flip.gate_ideal (.prodComm ..) _ D₂ _ i _ rfl (fun _ => rfl)]
      exact Amplify.near _ (h₂.near i)

lemma bridgeOK {B₁ B₂}
    (h₁ : BridgeOK ρ (φ.pull v) ε δ A₁ B₁)
    (h₂ : BridgeOK ρ (φ.flip.pull v) ε δ A₂ B₂) :
    BridgeOK ρ v ε δ (gates A₁ A₂) (gates B₁ B₂) where
  height
    | .inl i => (height _ _).trans (h₁.height i)
    | .inr i => (height _ _).trans (h₂.height i)
  near
    | .inl i => (φ.gate_bridge (.refl _) v h₁).near i
    | .inr i => (φ.flip.gate_bridge (.prodComm ..) v h₂).near i

lemma terminalOK (hb : φ.BoxOp wt₁ wt₂ wt)
    (h₁ : TerminalOK (φ.pull v) D₁ wt₁ c₁ ε δ σ A₁)
    (h₂ : TerminalOK (φ.flip.pull v) D₂ wt₂ c₂ ε δ σ A₂) :
    TerminalOK v (φ.panel D₁ D₂) wt (cost c₁ c₂) ε δ σ (gates A₁ A₂) := by
  obtain ⟨u, hu, h₁⟩ := h₁
  obtain ⟨w, hw, h₂⟩ := h₂
  refine ⟨fun h => φ.gl (u h.1) (w h.2), fun h => hb (hu _) (hw _), ?_⟩
  rintro (i|i)
  · obtain ⟨Z, hz, hn⟩ := h₁ i
    refine ⟨_, φ.gate_localizes (.refl _) _ D₁ _ D₂.frame (fun _ => rfl) _ _ w hz, ?_⟩
    simp only [gates, Sum.elim_inl, Function.comp_apply]
    rw [map_gate]
    exact Amplify.near _ hn
  · obtain ⟨Z, hz, hn⟩ := h₂ i
    refine ⟨_, φ.flip.gate_localizes (.prodComm ..) _ D₂ _ D₁.frame (fun _ => rfl) _ _ u hz, ?_⟩
    simp only [gates, Sum.elim_inr, Function.comp_apply]
    rw [map_gate]
    exact Amplify.near _ hn

lemma gatesOK (hb : φ.BoxOp wt₁ wt₂ wt)
    {F₁ F₂ : IntermediateField ℚ ℂ}
    (h₁ : GatesOK ρ (φ.pull v) D₁ wt₁ c₁ ε F₁ A₁)
    (h₂ : GatesOK ρ (φ.flip.pull v) D₂ wt₂ c₂ ε F₂ A₂) :
    GatesOK ρ v (φ.panel D₁ D₂) wt (cost c₁ c₂) ε (F₁ ⊔ F₂) (gates A₁ A₂) where
  ref := φ.refOK h₁.ref h₂.ref
  passage δ hd := by
    obtain ⟨B₁, hb₁, ht₁⟩ := h₁.passage δ (GK_antitone le_sup_left hd)
    obtain ⟨B₂, hb₂, ht₂⟩ := h₂.passage δ (GK_antitone le_sup_right hd)
    exact ⟨gates B₁ B₂, φ.bridgeOK hb₁ hb₂, fun σ hs => φ.terminalOK hb
      (ht₁ σ (GK_antitone le_sup_left hs)) (ht₂ σ (GK_antitone le_sup_right hs))⟩

end Panel

variable {ι₁ ι₂ : Type}
variable [DecidableEq ι₁] [DecidableEq ι₂] [Fintype ι₁] [Fintype ι₂]
variable {π₁ : Matrix ι₁ J₁ ℤ} {π₂ : Matrix ι₂ J₂ ℤ}
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {π : Matrix ι J ℤ}

omit [Fintype ι₁] [Fintype ι₂] [Fintype ι] in
/-- Main composition lemma. -/
lemma drive
    (hb : φ.BoxOp wt₁ wt₂ wt)
    (hexc : ∀ {S : Scale ℓ} {cmd₁ cmd₂ : Type}
      {g₁ : cmd₁ → GL J₁ ℤ} {g₂ : cmd₂ → GL J₂ ℤ} {c₁ c₂},
      Excites R₁ S π₁ wt₁ d₁ c₁ g₁ → Excites R₂ S π₂ wt₂ d₂ c₂ g₂ →
      Excites R S π wt d (cost c₁ c₂) (φ.join g₁ g₂))
    (h₁ : Driveable ρ ℓ R₁ π₁ wt₁ d₁) (h₂ : Driveable ρ ℓ R₂ π₂ wt₂ d₂) :
    Driveable ρ ℓ R π wt d := by
  obtain ⟨c₁, h₁⟩ := h₁
  obtain ⟨c₂, h₂⟩ := h₂
  refine ⟨cost c₁ c₂, ?_⟩
  filter_upwards [h₁, h₂] with a h₁ h₂
  filter_upwards [h₁, h₂] with B h₁ h₂
  filter_upwards [h₁, h₂] with L h₁ h₂
  obtain ⟨E₁, h₁⟩ := h₁
  obtain ⟨E₂, h₂⟩ := h₂
  refine ⟨E₁ + E₂, fun Y _ _ v ε he => ?_⟩
  obtain ⟨F₁, _, h₁⟩ := h₁ _ (φ.pull v) ε he
  obtain ⟨F₂, _, h₂⟩ := h₂ _ (φ.flip.pull v) ε he
  refine ⟨F₁ ⊔ F₂, inferInstance, ?_⟩
  filter_upwards [h₁, h₂] with k h₁ h₂
  obtain ⟨H₁, cmd₁, _, _, _, _, D₁, hd₁, he₁, A₁, ha₁⟩ := h₁
  obtain ⟨H₂, cmd₂, _, _, _, _, D₂, hd₂, he₂, A₂, ha₂⟩ := h₂
  exact ⟨H₁ × H₂, cmd₁ ⊕ cmd₂, inferInstance, inferInstance, inferInstance, inferInstance,
    φ.panel D₁ D₂, φ.valid hb hd₁ hd₂, hexc he₁ he₂, _, φ.gatesOK hb ha₁ ha₂⟩

end Fusion
end OAI.NumberTheory.Transcendence.Exponential.Transport
