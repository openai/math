module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Deposit
public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.LayerChains

/-! Composing relayed exits through a chain. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [Arith.Ambient R]

open Ctx
open Arith hiding width
open scoped Analysis.Langlands.Frobenius

open MatrixVolume
open scoped BlockNorm
variable {ι : Type} {S : Finset ι} {P Q : ι → ι → LProfile G}
  {k w : ι → ℝ}
variable {κ : Type}

open Finset Classical
variable [Fintype ι] {i : ι} {A B : ι → LProfile G} {F F' : LProfile G}
variable {u δ : ℝ} {b : Batch ℝ}


namespace Batch

variable {α : Type} (b c : Batch α)

def append : Batch α :=
  ⟨b.ι ⊕ c.ι, Sum.elim b.w c.w, Sum.elim b.val c.val⟩

lemma sum_append {X : Type*} [AddCommMonoid X] (f : ℝ → α → X) :
    ∑ j, f ((b.append c).w j) ((b.append c).val j) =
      ∑ j, f (b.w j) (b.val j) + ∑ j, f (c.w j) (c.val j) :=
  Fintype.sum_sum_type _

@[simp] lemma mass_append : (b.append c).mass = b.mass + c.mass :=
  b.sum_append c (fun x _ => x)

end Batch

/-- Extend column by zero. -/
def extend (κ : Type) {α : Type} [Zero α] (A : ι → α) : ι ⊕ κ → α :=
  Sum.elim A 0

variable {n : ℕ}

def block (κ : Type) (D : Sq n ι) : Sq n (ι ⊕ κ) :=
  MatrixVolume.attach D 0 0

section padding
omit [T2Space G] [SecondCountableTopology G]
variable [Fintype κ]

lemma cost_extend (B : ι → LProfile G) :
    cost univ (row (.inl i) (extend κ B)) = extend κ (cost univ (row i B)) := by
  ext (j|j)
  · simp [cost,row,Fintype.sum_sum_type,extend]
  · simp [cost,row,extend]

lemma border_extend (a : ℝ) (d : Border n ι) :
    border a (.inl i) (extend κ d.1, extend κ d.2) = block κ (border a i d) := by
  ext (j|j) (l|l) : 2 <;>
    simp [border_apply, block, MatrixVolume.attach, extend, diagVal]

lemma kick_extend (p : TimeMode G) (A B N : ι → LProfile G) (s a : ℝ) :
    border a (.inl i) (kick p (.inl i) (extend κ A) (extend κ B) (extend κ N) +
        s • dir p.dim (.inl i)) =
      block κ (border a i (kick p i A B N + s • dir p.dim i)) := by
  rw [← border_extend]
  congr 1
  apply Prod.ext <;> simp only [kick,cost_extend] <;>
    funext j <;> cases j <;> simp [extend,dir]

lemma Relays.zero {p : TimeMode G} {W : LProfile G → Prop} (hw : ExactWaves p W)
    (F F' A : LProfile G) : Relays p W F F' A 0 0 where
  wave := hw.zero
  slack := hw.zero
  null := LProfile.coord_zero _
  route := ⟨0, Or.inl rfl, by simp⟩

end padding

def balance (t : VTape R G) (p : TimeMode G) (i : ι) (A : ι → LProfile G)
    (u : ℝ) (F : LProfile G) : Border p.dim ι :=
  deposit p i A F - (((t.k.T u).d (t.kernel u F)).toReal / t.k.mult) • dir p.dim i

namespace Model

variable {t : VTape R G} {p : TimeMode G} {W : LProfile G → Prop} {a : ℝ}
  (h : Model t p W a)
include h

structure Manifest (h : Model t p W a) (i : ι) (A : ι → LProfile G) (δ ε u : ℝ)
    (F F' : LProfile G) (β : Batch (Border p.dim ι)) : Prop where
  nonneg : ∀ j, 0 ≤ β.w j
  mass : β.mass = F'.mass - F.mass
  herm : ∀ j, Herm p.alg (border a i (β.val j))
  mean : ‖(∑ j, β.w j • β.val j) - (t.balance p i A u F' - t.balance p i A u F)‖ ≤ ε
  bound {κ : Type} [Fintype κ] {D : Sq p.dim (ι ⊕ κ)}
      {P : ι ⊕ κ → ι ⊕ κ → LProfile G} (hp : Presents p W univ P D)
      (hk : ∀ j, 0 ≤ width a D j) :
    t.score (width a D) u P (.inl i) (extend κ A) F -
      t.score (width a D) u P (.inl i) (extend κ A) F' ≤
      ∑ j, β.w j * h.V.v (D + block κ (border a i (β.val j))) +
        δ * β.mass * errorProduct (.inl i) (extend κ A) (width a D)

def Trail (h : Model t p W a) (i : ι) (A : ι → LProfile G) (δ ε : ℝ)
    (F F' : LProfile G) : Prop :=
  ∀ᶠ u in atTop, ∃ β, Manifest h i A δ ε u F F' β

variable {ε : ℝ}
variable {h} in
lemma Trail.trans {ε₁ ε₂ : ℝ} {F'' : LProfile G}
    (h₁ : Trail h i A δ ε₁ F F') (h₂ : Trail h i A δ ε₂ F' F'')
    (he : ε₁ + ε₂ ≤ ε) : Trail h i A δ ε F F'' := by
  filter_upwards [h₁,h₂] with u hu₁ hu₂
  obtain ⟨β,hb⟩ := hu₁
  obtain ⟨γ,hc⟩ := hu₂
  refine ⟨β.append γ, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (j|j); exact hb.nonneg _; exact hc.nonneg _
  · rw [Batch.mass_append, hb.mass,hc.mass]; ring
  · rintro (j|j); exact hb.herm _; exact hc.herm _
  · rw [Batch.sum_append _ _ (fun w d => w • d),
      ← sub_add_sub_cancel (t.balance p i A u F'') (t.balance p i A u F'),
      add_comm (t.balance p i A u F'' - _), add_sub_add_comm]
    exact (norm_add_le ..).trans ((add_le_add hb.mean hc.mean).trans he)
  · intro κ _ D P hp hk
    rw [Batch.sum_append _ _ (fun w d => w * h.V.v (D + block κ (border a i d))),
      Batch.mass_append, mul_add, add_mul, add_add_add_comm]
    exact (sub_add_sub_cancel _ _ _).symm.le.trans (add_le_add (hb.bound hp hk) (hc.bound hp hk))

variable [ChargeTensorAPI] {N : ι → LProfile G}

lemma layer_trail (hf : t.Tall F) (hf' : t.Tall F') (hle : F ≤ F')
    (hr : ∀ j, Relays p W F F' (A j) (B j) (N j))
    (he : ‖(F'.mass - F.mass) • kick p i A B N -
      (deposit p i A F' - deposit p i A F)‖ ≤ ε)
    (hd : 0 < δ) : Trail h i A δ ε F F' := by
  filter_upwards [hf,hf', eventually_ge_atTop F.mass, eventually_ge_atTop F'.mass]
    with u hf hf' hm hm'
  have hu := F.mass_nonneg.trans hm
  obtain ⟨b,hb⟩ := exists_exit hf hf' (h.kernel_anti hu hle) hd h.mult_pos
  have mass : b.mass = F'.mass - F.mass := by
    rw [hb.mass,h.rk_kernel hu,h.rk_kernel hu,max_eq_left (sub_nonneg.mpr hm),
      max_eq_left (sub_nonneg.mpr hm'), ← mul_sub, mul_div_cancel_left₀ _ h.mult_pos.ne']
    ring
  let v := kick p i A B N
  refine ⟨⟨_,b.w,fun j => v + b.val j • dir p.dim i⟩,hb.nonneg,mass,?_,?_,?_⟩
  · intro j
    refine herm_border _ _ fun l => ?_
    simpa [v,kick,dir] using (B l).coord_mem p
  · change ‖(∑ j, b.w j • (v + b.val j • dir p.dim i)) - _‖ ≤ _
    simp only [smul_add,smul_smul,sum_add_distrib, ← Finset.sum_smul]
    rw [show ∑ j, b.w j = _ from mass, hb.mean, sub_div, sub_smul _ _ (dir _ _),balance,balance]
    convert he using 2
    unfold v
    abel
  · intro κ _ D P hp hk
    have hr' : ∀ j, Relays p W F F' (extend κ A j) (extend κ B j) (extend κ N j)
      | .inl j => hr j
      | .inr _ => Relays.zero h.toExactWaves ..
    have e := h.relay_layer (i := .inl i) hp hk hu hle hr' hd.le hb
    simp only [kick_extend] at e
    exact e

/-- Relay along an entire chain. -/
lemma trail (ha : ∀ j, W (A j))
    (hf : t.Tall F) (hf' : t.Tall F') (hle : F ≤ F')
    (hd : 0 < δ) (he : 0 < ε) : Trail h i A δ ε F F' := by
  obtain ⟨K,hK,hk⟩ := tail_bound p i A (kick p i A 0 0) F' (half_pos he)
  let r := (ε/2)/(F'.mass + 1)
  have hm := F'.mass_nonneg
  have hr : 0 < r := by unfold r; positivity
  let M X Y := Trail h i A δ (r * (LProfile.mass Y - LProfile.mass X)) X Y
  obtain ⟨Q,hQ,_,hq,hT,heq⟩ := h.chain M (fun hm₁ hm₂ => Trail.trans hm₁ hm₂ (by linarith))
    (fun y => by
      obtain ⟨U,hU,η,hη,hl⟩ := local_deposit p i A h.toExactWaves ha y hr
      refine ⟨U,hU,η,hη,fun X Y hx hy hxy Z hz hZ => ?_⟩
      obtain ⟨_,_,hr,he⟩ := hl X Y hxy Z hz hZ
      exact h.layer_trail hx hy hxy hr he hd) hK hf' F hf hle
  refine Trail.trans hQ (h.layer_trail hT hf' hq (B := 0) (N := 0)
    (fun _ => Relays.zero h.toExactWaves ..) (hk Q hq heq) hd) ?_
  have e : r * (Q.mass - F.mass) ≤ r * (F'.mass + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [F.mass_nonneg,LProfile.mass_mono hq]) hr.le
  have : r * (F'.mass + 1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  linarith

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Model
