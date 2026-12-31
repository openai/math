module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Badge
public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Block.Section.Tile
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Hot
import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Stitch
import OAI.NumberTheory.Langlands.FinLaw.Uniform
import OAI.NumberTheory.Langlands.FinLaw.Entropy

/-!
# Leak and list size

A good tile pairing forces a big intersection of reads. Conversely,
pairing is good whenever the list cost is small. The slope controlling
list-cost is the dot product of directions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open GaloisReciprocity Tiles Block Real

lemma big_fiber {A B : Type} [Finite A] [Nonempty A] (f : A → B)
    {u : ℝ} (h : (FinLaw.unif A).entropy f ≤ u) :
    ∃ y, exp (log (Nat.card A) - u) ≤ Nat.card {x // f x = y} := by
  let P := FinLaw.unif A
  let cost (x : A) := (P.map f).info (f x)
  obtain ⟨x,_,lo⟩ := Finset.exists_min_image _ cost P.support_nonempty
  have hx : cost x ≤ u :=
    le_trans (P.le_expect lo) (by rwa [FinLaw.entropy_eq] at h)
  refine ⟨f x,?_⟩
  have a : 0 < (Nat.card A : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have b : 0 < (Nat.card {z // f z = f x} : ℝ) := by
    let : Nonempty {z // f z = f x} := ⟨⟨x,rfl⟩⟩
    exact Nat.cast_pos.mpr Nat.card_pos
  rw [← Real.le_log_iff_exp_le b]
  dsimp [cost,P,FinLaw.info] at hx
  rw [FinLaw.map_unif_apply,Real.log_div b.ne' a.ne'] at hx
  linarith

lemma joint_fiber [EN.InformationBoundResults] {S : Static} {C : Climate S}
    (h : C.Valid) {A X Y : Alphabet} (x : Port X A) (y : Port Y A)
    {u : ℝ} (pu : 0 < u) {e : ℝ}
    (g : u^2 * (log (Nat.card Y) - e) ≤ pairing (C.tag x u) (C.tag y u)) :
    ∃ t, exp ((log (Nat.card A) - log (Nat.card X)) - e) ≤
      Nat.card {w // (x.get w,y.get w) = t} := by
  rw [sub_sub]
  apply big_fiber
  let := h.cone
  rw [pair_tags h x y pu.le pu.le,pow_two] at g
  have g := ((mul_le_mul_iff_right₀ (mul_pos pu pu)).mp g).trans
    (EN.pairing_tag_le h.hasRate x.piece y.piece)
  simp only [FinLaw.mutualInfo,one_mul,Port.piece_apply] at g
  linarith [(FinLaw.unif A).entropy_le_log_card x.piece,
    (FinLaw.unif A).entropy_le_log_card y.piece]

variable [PeriodRings] {p : ℕ} [Fact p.Prime]

namespace Badge

variable {X : Input p} (r : Badge X)

def offset (u v : X.V r.m) (w : r.left) : D p r.m :=
  (1 + v ⬝ᵥ u) * up r.b w.1 + v ⬝ᵥ w.2

lemma view (u v : X.V r.m) (z : r.word) :
    (r.y v).get z = r.tile.view (v ⬝ᵥ u) (r.offset u v ((r.x u).get z))
      (lo r.b r.f z.1) := by
  rw [read_y, read_x, Block.Section.view]
  apply congrArg
  simp only [offset,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  linear_combination -(1+v ⬝ᵥ u)*r.tile.rep_up z.1

lemma hits (u v : X.V r.m) (w : r.left) (t : D p r.f) :
    Nat.card {z // ((r.x u).get z,(r.y v).get z) = (w,t)} ≤
      (r.tile.hits (v ⬝ᵥ u) (r.offset u v w) t).ncard := by
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective (fun z => ⟨lo r.b r.f z.val.1,?_⟩) ?_
  · obtain ⟨z,h⟩ := z
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact (r.view u v z).symm
  · rintro ⟨z,hz⟩ ⟨a,ha⟩ e
    have low : lo r.b r.f z.1 = lo r.b r.f a.1 := congrArg Subtype.val e
    have g := (Prod.mk.inj hz).1.trans (Prod.mk.inj ha).1.symm
    rw [read_x,read_x] at g
    obtain ⟨hi,tail⟩ := Prod.mk.inj g
    have f : z.1 = a.1 := by
      rw [← r.tile.rep_up z.1,low,hi,r.tile.rep_up]
    rw [f] at tail
    exact Subtype.ext (Prod.ext f (sub_left_injective tail))

lemma space :
    log (Nat.card r.word) - log (Nat.card r.left) = r.weight := by
  rw [r.card_left,word,X.card_dial]
  simp only [Nat.cast_pow, log_pow, weight, m, Input.q, Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  ring

lemma amp : 0 < r.drum.amp := inv_pos.mpr (sqrt_pos.mpr r.weight_pos)

lemma amp_sq : r.drum.amp^2 = r.weight⁻¹ := by
  change (√r.weight)⁻¹ ^ 2 = _
  rw [inv_pow,sq_sqrt r.weight_pos.le]

lemma refund (e : ℝ) :
    r.drum.amp^2 * (log (Nat.card (bit p r.f)) - e) = 3 - e/r.weight := by
  have : log (Nat.card (bit p r.f)) = 3*r.weight := by
    rw [card_bit,Nat.cast_pow,log_pow,f,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]; rfl
  rw [this,r.amp_sq]
  have := r.weight_pos
  field_simp

variable {S : Static} (C : Climate S)

def signal (u v : X.V r.m) :=
  pairing (C.tag (r.x u) r.drum.amp) (C.tag (r.y v) r.drum.amp)

variable {C} (h : C.Valid)
include h

lemma detect [EN.InformationBoundResults] (u v : X.V r.m)
    {e : ℝ} (g : 3 - e/r.weight ≤ r.signal C u v) :
    ∃ z t, exp (r.weight-e) ≤ (r.tile.hits (v ⬝ᵥ u) z t).ncard := by
  obtain ⟨⟨w,t⟩,l⟩ := joint_fiber h _ _ r.amp ((r.refund e).le.trans g)
  rw [r.space] at l
  exact ⟨_,_,l.trans (Nat.cast_le.mpr (r.hits u v w t))⟩

variable [EN.PredictionResults]

lemma brighten (u v : X.V r.m)
    {e : ℝ} (fee : (r.tile.errors (v ⬝ᵥ u)).ncard ≤ exp e) :
    3 - 2*e/r.weight ≤ r.signal C u v := by
  rw [← r.refund, sq]
  apply predict_hot h (r.x u) (r.y v) r.amp.le r.amp.le (fun w => r.tile.hi (r.offset u v w))
  refine (entropy_list _ _ _ id _ fee ?_).trans_eq (log_exp e)
  intro z
  refine ⟨_, ?_, rfl⟩
  exact ⟨_, _, congrArg₂ (· - ·) (r.view u v z).symm rfl⟩

lemma low_cost (v : X.V r.m)
    {e : ℝ} (fee : (r.tile.errors 0).ncard ≤ exp e) :
    dist (C.tag (r.duo v) r.drum.amp) (C.tag (r.x 0) r.drum.amp)^2 ≤ 4*(e/r.weight) := by
  rw [div_eq_inv_mul, ← r.amp_sq]
  let : AddCommGroup r.left := inferInstanceAs (AddCommGroup (D p r.f × X.V r.m))
  apply predict_near h (r.x 0) (r.duo v) r.amp.le (fun w => (r.tile.hi (r.offset 0 v w), w.2)) rfl
  rw [← dotProduct_zero v] at fee
  refine (entropy_list _ _ _ (fun x => (x,0)) _ fee ?_).trans_eq (log_exp e)
  intro z
  let a := r.offset 0 v ((r.x 0).get z)
  refine ⟨(r.y v).get z - r.tile.hi a, ?_, Prod.ext rfl ?_⟩
  · exact ⟨a,_, congrArg₂ (· - ·) (r.view 0 v z).symm rfl⟩
  · change z.2 - (z.2 - z.1 • (0 : X.V _)) = 0
    simp

end Badge
end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
