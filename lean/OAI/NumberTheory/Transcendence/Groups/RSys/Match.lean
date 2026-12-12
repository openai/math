module

public import OAI.NumberTheory.Transcendence.Groups.RSys.MatchDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Hom
import OAI.NumberTheory.Transcendence.Groups.RSys.Reindex

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix Function
open scoped Kronecker

variable {K L K' L' : IntermediateField ℚ ℂ} {I J E I' J' E' : Type*}
variable {n m a b : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]

section bridge

variable (σ : GalC) (X : RSys K I n) (Y : RSys L J n)
    (X' : RSys K I m) (Y' : RSys L J m)

lemma P_mul_bridge :
    Y.P * X.bridge Y σ = twist σ X.P :=
  mul_inv_cancel_left _ _

lemma bridge_mul (τ : GalC) (Z : RSys K' I' n) :
    X.bridge Z (τ * σ) = Y.bridge Z τ * twist τ (X.bridge Y σ) := by
  simp [bridge, twist_mul, mul_assoc]
  rfl

lemma bridge_inv :
    Y.bridge X σ⁻¹ = twist σ⁻¹ (X.bridge Y σ)⁻¹ := by
  simp [bridge, twist_mul]
  exact (twist_symm_twist σ X.P).symm

@[simp] lemma unit_bridge :
    (unit K I).bridge (unit L J) σ = 1 := by simp [bridge]

@[simp] lemma sum_bridge :
    (X.sum X').bridge (Y.sum Y') σ = glSum (X.bridge Y σ, X'.bridge Y' σ) := by
  rw [bridge, bridge, bridge, sum_P, sum_P, twist_glSum, ← map_inv, ← map_mul]
  rfl

@[simp] lemma tens_bridge :
    (X.tens X').bridge (Y.tens Y') σ = glTens (X.bridge Y σ, X'.bridge Y' σ) := by
  rw [bridge, bridge, bridge, tens_P, tens_P, twist_glTens, ← map_inv, ← map_mul]
  rfl

@[simp] lemma dual_bridge :
    X.dual.bridge Y.dual σ = glDual (X.bridge Y σ) := by
  simp [bridge, twist_glDual]

@[simp] lemma eval_bridge (u : TensorExpr) :
    (X.eval u).bridge (Y.eval u) σ = u.eval (X.bridge Y σ) := by
  simp [bridge, TensorExpr.twist_eval]

@[simp] lemma reindex_bridge (e : n ≃ m) :
    (X.reindex e).bridge (Y.reindex e) σ = glReindex e (X.bridge Y σ) := by
  simp [bridge, twist_glReindex]

lemma twist_dR_eq_dR_iff (f g : Matrix m n ℂ) :
    twist σ (X.dR X' f) = Y.dR Y' g ↔
      g * (X.bridge Y σ).val = (X'.bridge Y' σ).val * twist σ f := by
  have h : twist σ (X.dR X' f) * (twist σ X.P).val = (twist σ X'.P).val * twist σ f :=
    msq_map σ.toRingHom (X.dR_comm X' f)
  constructor
  · intro he
    rw [he] at h
    exact msq_mul (Y.dR_comm_inv Y' g) h
  · intro he
    refine mat_cancel_right (msurj_gl (twist σ X.P)) ?_
    rw [h, ← X.P_mul_bridge σ Y, ← X'.P_mul_bridge σ Y']
    exact (msq_mul (Y.dR_comm Y' g) he).symm

end bridge

variable {σ : GalC}
variable {X : RSys K I n} {Y : RSys L J n} {c : E → GL n ℂ}
  {X' : RSys K I m} {Y' : RSys L J m} {c' : E → GL m ℂ}
  {X₂ : RSys K I a} {Y₂ : RSys L J a} {c₂ : E → GL a ℂ}
  {X₂' : RSys K I b} {Y₂' : RSys L J b} {c₂' : E → GL b ℂ}
  {f g : Matrix m n ℂ}

namespace MatchedHom

lemma bridge_comm (h : MatchedHom σ X Y c X' Y' c' f g) :
    g * (X.bridge Y σ).val = (X'.bridge Y' σ).val * f := by
  have he := (twist_dR_eq_dR_iff ..).mp h.dR
  rwa [h.fst.rat σ (.rat σ)] at he

lemma minj_iff (h : MatchedHom σ X Y c X' Y' c' f g) :
    Injective g.mulVec ↔ Injective f.mulVec := by
  rw [← minj_mul_iff_left (mbij_gl (X.bridge Y σ)), h.bridge_comm,
    minj_mul_iff_right (minj_gl _)]

lemma msurj_iff (h : MatchedHom σ X Y c X' Y' c' f g) :
    Surjective g.mulVec ↔ Surjective f.mulVec := by
  rw [← msurj_mul_iff_left (msurj_gl (X.bridge Y σ)), h.bridge_comm,
    msurj_mul_iff_right (mbij_gl _)]

lemma unique {g'} (h : MatchedHom σ X Y c X' Y' c' f g)
    (h' : MatchedHom σ X Y c X' Y' c' f g') : g = g' :=
  (Y.dR_injective Y') (h.dR.symm.trans h'.dR)

lemma id : MatchedHom σ X Y c X Y c 1 1 where
  fst := X.isHom_id
  snd := Y.isHom_id
  dR := by rw [dR_one, dR_one, twist_one]
  comm _ := by rw [Matrix.mul_one, Matrix.one_mul]

lemma comp {f₂ g₂} (h₂ : MatchedHom σ X' Y' c' X₂ Y₂ c₂ f₂ g₂)
    (h : MatchedHom σ X Y c X' Y' c' f g) :
    MatchedHom σ X Y c X₂ Y₂ c₂ (f₂ * f) (g₂ * g) where
  fst := h₂.fst.comp h.fst
  snd := h₂.snd.comp h.snd
  dR := by rw [dR_mul _ X', dR_mul _ Y', twist_matrix_mul, h.dR, h₂.dR]
  comm e := msq_mul (h₂.comm e) (h.comm e)

lemma dual (h : MatchedHom σ X Y c X' Y' c' f g) :
    MatchedHom σ X'.dual Y'.dual (fun e => glDual (c' e))
      X.dual Y.dual (fun e => glDual (c e)) fᵀ gᵀ where
  fst := h.fst.dual
  snd := h.snd.dual
  dR := by rw [dR_dual, dR_dual, twist_matrix_transpose, h.dR]
  comm e := (msq_dual (h.comm e).symm).symm

lemma swap (h : MatchedHom σ X Y c X' Y' c' f g) :
    MatchedHom σ⁻¹ Y X c⁻¹ Y' X' c'⁻¹ g f where
  fst := h.snd
  snd := h.fst
  dR := by rw [← h.dR]; exact twist_symm_twist σ _
  comm e := (msq_inv (h.comm e).symm).symm

lemma restrict (h : MatchedHom σ X Y c X' Y' c' f g) (hK : K ≤ K') (hL : L ≤ L')
    (i : I' → I) (j : J' → J) (r : E' → E) :
    MatchedHom σ (X.restrict K' i) (Y.restrict L' j) (c ∘ r)
      (X'.restrict K' i) (Y'.restrict L' j) (c' ∘ r) f g where
  fst := h.fst.restrict hK i
  snd := h.snd.restrict hL j
  dR := h.dR
  comm _ := h.comm _

lemma sum {f₂ g₂} (h : MatchedHom σ X Y c X' Y' c' f g)
    (h₂ : MatchedHom σ X₂ Y₂ c₂ X₂' Y₂' c₂' f₂ g₂) :
    MatchedHom σ (X.sum X₂) (Y.sum Y₂) (fun e => glSum (c e, c₂ e))
      (X'.sum X₂') (Y'.sum Y₂') (fun e => glSum (c' e, c₂' e))
      (fromBlocks f 0 0 f₂) (fromBlocks g 0 0 g₂) := by
  have hf := h.fst.sum h₂.fst
  refine ⟨hf, h.snd.sum h₂.snd, ?_, fun e => (msq_sum (h.comm e).symm (h₂.comm e).symm).symm⟩
  rw [twist_dR_eq_dR_iff, sum_bridge, sum_bridge, hf.rat σ (.rat σ)]
  exact msq_sum h.bridge_comm h₂.bridge_comm

lemma tens {f₂ g₂} (h : MatchedHom σ X Y c X' Y' c' f g)
    (h₂ : MatchedHom σ X₂ Y₂ c₂ X₂' Y₂' c₂' f₂ g₂) :
    MatchedHom σ (X.tens X₂) (Y.tens Y₂) (fun e => glTens (c e, c₂ e))
      (X'.tens X₂') (Y'.tens Y₂') (fun e => glTens (c' e, c₂' e))
      (f ⊗ₖ f₂) (g ⊗ₖ g₂) := by
  have hf := h.fst.tens h₂.fst
  refine ⟨hf, h.snd.tens h₂.snd, ?_, fun e => (msq_tens (h.comm e).symm (h₂.comm e).symm).symm⟩
  rw [twist_dR_eq_dR_iff, tens_bridge, tens_bridge, hf.rat σ (.rat σ)]
  exact msq_tens h.bridge_comm h₂.bridge_comm

end MatchedHom

variable {B : MatchPred K I L J E}

namespace Matches

lemma mono' (h : Matches σ B X' Y' c') (hm : MatchedHom σ X Y c X' Y' c' f g)
    (hi : Injective f.mulVec) : Matches σ B X Y c :=
  h.mono hm hi (hm.minj_iff.mpr hi)

lemma epi' (h : Matches σ B X Y c) (hm : MatchedHom σ X Y c X' Y' c' f g)
    (hs : Surjective f.mulVec) : Matches σ B X' Y' c' :=
  h.epi hm hs (hm.msurj_iff.mpr hs)

lemma reindex (h : Matches σ B X Y c) (e : n ≃ m) :
    Matches σ B (X.reindex e) (Y.reindex e) (fun i => glReindex e (c i)) :=
  h.epi' ⟨X.isHom_reindex e, Y.isHom_reindex e,
    by rw [dR_reindex, dR_reindex, twist_basisMap],
    fun _ => (msq_glReindex ..).symm⟩ (mbij_basisMap _).2

lemma changeFrames (h : Matches σ B X Y c) {b b' d d' : GL n ℂ}
    (hb : IsRationalPoint ℚ b) (hd : IsRationalPoint K d)
    (hb' : IsRationalPoint ℚ b') (hd' : IsRationalPoint L d')
    (he : twist σ d = d') :
    Matches σ B (X.changeFrames b d) (Y.changeFrames b' d')
      (fun i => b' * c i * b⁻¹) :=
  h.epi' ⟨isHom_changeFrames hb hd, isHom_changeFrames hb' hd',
    by rw [dR_changeFrames, dR_changeFrames, ← he]; rfl,
    fun _ => by rw [← Units.val_mul, inv_mul_cancel_right]; rfl⟩ (msurj_gl _)

lemma le {C : MatchPred K I L J E} (h : B ≤ Matches σ C) :
    Matches σ B ≤ Matches σ C := by
  intro _ _ _ _ _ _ hm
  induction hm with
  | of hb => exact h _ _ _ _ _ _ hb
  | mono _ hm hf hg ih => exact ih.mono hm hf hg
  | epi _ hm hf hg ih => exact ih.epi hm hf hg

lemma restrict {B' : MatchPred K' I' L' J' E'} (h : Matches σ B X Y c)
    (hK : K ≤ K') (hL : L ≤ L') (i : I' → I) (j : J' → J) (r : E' → E)
    (hs : ∀ {u : Type} [DecidableEq u] [Fintype u] {U : RSys K I u} {V d},
      B U V d → Matches σ B' (U.restrict K' i) (V.restrict L' j) (d ∘ r)) :
    Matches σ B' (X.restrict K' i) (Y.restrict L' j) (c ∘ r) := by
  induction h with
  | of hb => exact hs hb
  | mono _ hm hf hg ih => exact ih.mono (hm.restrict hK hL i j r) hf hg
  | epi _ hm hf hg ih => exact ih.epi (hm.restrict hK hL i j r) hf hg

lemma swap {C : MatchPred L J K I E} (h : Matches σ B X Y c)
    (hs : ∀ {u : Type} [DecidableEq u] [Fintype u] {U : RSys K I u} {V d},
      B U V d → Matches σ⁻¹ C V U d⁻¹) :
    Matches σ⁻¹ C Y X c⁻¹ := by
  induction h with
  | of hb => exact hs hb
  | mono _ hm hf hg ih => exact ih.mono hm.swap hg hf
  | epi _ hm hf hg ih => exact ih.epi hm.swap hg hf

lemma fst (h : Matches σ B X Y c) {p : Pred K I} (hp : p.TensorClosed)
    (hB : ∀ {u : Type} [DecidableEq u] [Fintype u] {U : RSys K I u} {V d},
      B U V d → p U) : p X := by
  induction h with
  | of hb => exact hB hb
  | mono _ hm hf _ ih => exact hp.subquotient ih (.of_mono hm.fst hf)
  | epi _ hm hf _ ih => exact hp.subquotient ih (.of_epi hm.fst hf)

lemma snd (h : Matches σ B X Y c) {q : Pred L J} (hq : q.TensorClosed)
    (hB : ∀ {u : Type} [DecidableEq u] [Fintype u] {U : RSys K I u} {V d},
      B U V d → q V) : q Y := by
  induction h with
  | of hb => exact hB hb
  | mono _ hm _ hg ih => exact hq.subquotient ih (.of_mono hm.snd hg)
  | epi _ hm _ hg ih => exact hq.subquotient ih (.of_epi hm.snd hg)

lemma dual (h : Matches σ B X Y c) (hb : B.TensorClosed) :
    Matches σ B X.dual Y.dual (fun e => glDual (c e)) := by
  induction h with
  | of h => exact .of (hb.dual h)
  | mono _ hm hf _ ih => exact ih.epi' hm.dual (msurj_transpose.mpr hf)
  | epi _ hm hf _ ih => exact ih.mono' hm.dual (minj_transpose.mpr hf)

lemma sum (h : Matches σ B X Y c) (h' : Matches σ B X' Y' c') (hb : B.TensorClosed) :
    Matches σ B (X.sum X') (Y.sum Y') (fun e => glSum (c e, c' e)) := by
  induction h with
  | mono _ hm hf _ ih => exact ih.mono' (hm.sum .id) (minj_sum hf minj_one)
  | epi _ hm hf _ ih => exact ih.epi' (hm.sum .id) (msurj_sum hf msurj_one)
  | of h =>
    induction h' with
    | of h' => exact .of (hb.sum h h')
    | mono _ hm hf _ ih => exact ih.mono' (MatchedHom.id.sum hm) (minj_sum minj_one hf)
    | epi _ hm hf _ ih => exact ih.epi' (MatchedHom.id.sum hm) (msurj_sum msurj_one hf)

lemma tens (h : Matches σ B X Y c) (h' : Matches σ B X' Y' c') (hb : B.TensorClosed) :
    Matches σ B (X.tens X') (Y.tens Y') (fun e => glTens (c e, c' e)) := by
  induction h with
  | mono _ hm hf _ ih => exact ih.mono' (hm.tens .id) (minj_kronecker hf minj_one)
  | epi _ hm hf _ ih => exact ih.epi' (hm.tens .id) (msurj_kronecker hf msurj_one)
  | of h =>
    induction h' with
    | of h' => exact .of (hb.tens h h')
    | mono _ hm hf _ ih => exact ih.mono' (MatchedHom.id.tens hm) (minj_kronecker minj_one hf)
    | epi _ hm hf _ ih => exact ih.epi' (MatchedHom.id.tens hm) (msurj_kronecker msurj_one hf)

end Matches

namespace MatchPred.TensorClosed

lemma «matches» (hb : B.TensorClosed) (σ : GalC) : (Matches σ B).TensorClosed where
  unit := .of hb.unit
  sum := by intro _ _ _ _ _ _ _ _ _ _ _ _ h h'; exact h.sum h' hb
  tens := by intro _ _ _ _ _ _ _ _ _ _ _ _ h h'; exact h.tens h' hb
  dual := by intro _ _ _ _ _ _ h; exact h.dual hb

lemma eval (hb : B.TensorClosed) (h : B X Y c) (u : TensorExpr) :
    B (X.eval u) (Y.eval u) (fun e => u.eval (c e)) := by
  induction u with
  | x => exact h
  | one => exact hb.unit
  | plus _ _ hi hj => exact hb.sum hi hj
  | tens _ _ hi hj => exact hb.tens hi hj
  | dual _ hi => exact hb.dual hi

end MatchPred.TensorClosed
end OAI.NumberTheory.Transcendence.Groups.RSys
