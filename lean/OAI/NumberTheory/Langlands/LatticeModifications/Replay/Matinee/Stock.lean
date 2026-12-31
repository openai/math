module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Bound
public import OAI.NumberTheory.Langlands.Recording.DeskWidth
public import OAI.NumberTheory.Langlands.Recording.Permutations
import OAI.NumberTheory.Langlands.WidthTransport
import OAI.NumberTheory.Langlands.Recording.WireTransport
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Recording.WireRepeat

/-! # Transport the width seed -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Matinee

open CategoryTheory.Langlands

open Recording Obstruction
open scoped Ac BigOperators

def rows (b : ℕ) : ℝ := Fintype.card (Places b)

variable {C D E : Ac.{0}} [Abel C] [Abel D] [Abel E]

private lemma seq_cut {f : AF C D} (hf : f.Exact) (g : AF E C)
    {S : Type} [Finite S] {X : S → E} (U : Sb (bipro X)) :
    f.biproCut (g.biproCut U) = (g.seq f).biproCut U := by
  have e : f.map (g.biproIso X).hom ≫ₐ (f.biproIso _).hom =
      ((g.seq f).biproIso X).hom := by
    refine bipro.ext_in fun i => ?_
    rw [Mor.seq_assoc, AF.biproIso_hom_proj, ← AF.map_seq, AF.biproIso_hom_proj]
    exact ((g.seq f).biproIso_hom_proj X i).symm
  change (f.biproIso _).hom.push (f.sub ((g.biproIso _).hom.push _)) =
    ((g.seq f).biproIso _).hom.push ((g.seq f).sub _)
  rw [hf.sub_push, ← Mor.seq_push, e, hf.rightExact.seq_sub]

variable [Measured D] [LengthComplete D]

private lemma rms {S : Type} [Fintype S] {Y : D} (hy : 0 < len D Y) (x : S → ℝ) :
    Score.chargeRms (fun _ => Y) x ^ 2 = 𝔼 s, x s ^ 2 := by
  rw [Score.chargeRms_sq]
  simp [← Finset.mul_sum, Length.apply_bipro, Fintype.expect_eq_sum_div_card, div_eq_mul_inv]
  field_simp

/-- Width seed at size b, after realization via f with sectors and cuts
available before realization. -/
def Stock (f : AF C D) (b : ℕ) (H : ℝ) : Prop :=
  ∃ (X : Sectors b → C) (F : Score (Sb (bipro fun s => f (X s))))
    (p : Sectors b → Equiv.Perm (Places b)) (m : Places b → Places b → ℝ),
    0 < len D (bipro fun s => f (X s)) ∧
    F.InRange (-√(rows b)) √(rows b) ∧
    (∀ t, ∃ u, f.biproCut u = F.ge t) ∧
    EventLoss F p 1 ∧ bitCost F p ≤ H * √(rows b) / √b ∧
    (∀ i j, |m i j| = 1) ∧
    Score.chargeRms (fun s => f (X s)) (edgeCharge p m) ≤ H ∧
    √(rows b) / H ≤ F.width (edgeCharge p m)

lemma stock [Measured E] [LengthComplete E]
    {f : AF C D} (hf : f.Exact) {g : AF E C}
    {k : ℝ} (hg : (g.seq f).Scales k) (hk : 0 < k)
    {b : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (h : ReadPerm E (Places b) (Sectors b) b H) :
    Stock f b H := by
  obtain ⟨V,hV,F,p,m,_,r,_,l,c,s,t,w⟩ := h
  have y : 0 < len D (f (g V)) := (hg.len_mul V).symm ▸ mul_pos hk hV
  refine ⟨fun _ => g V,hg.biproScore F,p,m,?_,r.mapScore (hg.biproRankHom _),?_,
    l.biproScore hg,(bitCost_biproScore F hg hk p).trans_le c,s,?_,?_⟩
  · rw [Length.apply_bipro]
    exact Finset.sum_pos (fun _ _ => y) Finset.univ_nonempty
  · exact fun t => ⟨_, seq_cut hf g (F.ge t)⟩
  · exact le_of_sq_le_sq ((rms y _).trans_le t) hH
  · exact w.trans_eq (hg.width_biproScore F hk _).symm

variable [Tensor C] [Tensor D] [TensorMeasured D] {M : Ac.{0}} [Abel M]
  {W : Backstage C M} {f : TFun C D}

omit [Abel C] [Abel M] [LengthComplete D] in
private lemma desk_pos {I L : Type} (T : Script W I L)
    (h : ∀ i, 0 < len D (f (W.see (W.act (T.left i) T.right)))) :
    (T.desk.roomVia f).Pos := by
  have p i : 0 < len D (f (T.left i)) * len D (f (W.see T.right)) := by
    rw [← len_tObj, (len D).iso (f.mul _ _), ← (len D).iso (f.iso (W.over _ _))]
    exact h i
  exact ⟨fun i => pos_of_mul_pos_left (p i) ((len D).nonneg _),
    fun i => pos_of_mul_pos_right (p i) ((len D).nonneg _)⟩

/-- Motion bit fee for given repetition. -/
def toll (b : ℕ) (H K : ℝ) := 2 * K * H / √b

variable [HasDeskWidth] [TensorExact C] [QLinear D]

/-- The seed contradicts a cheap reader:
width bounded above by the cube obstruction for some corners,
below by the recording estimate from cheap signs for every corner. -/
lemma reject (upper : WidthBound)
    {J L : Type} [Fintype J] [Fintype L] [LinearOrder L] {r : C → ℝ}
    {b : ℕ} {H ε : ℝ} {q : Params} {B : Book M J L} {t : Tally L} {P : Reader W J L}
    (hw : W.Good) (hf : f.Exact) (hr : ∀ x, len D (f x) = r x)
    (seed : Stock f.toAF b H)
    (hq : q.Valid) (hδ : q.Tiny (Fintype.card J))
    (K : Type) [Fintype K] (hk : q.K = Fintype.card K) (hR : q.R = rows b)
    (hb : B.Valid W r q.H q.δ) (ht : t.Fits q) (hp : P.Valid r B t q.H q.S)
    (he : 0 ≤ ε) (gap : 1 / q.H + 4 * H * ε ≤ 1 / H) (hm : H ≤ q.H)
    (cheap : ∀ ξ : Places b → J → Bool, ((P.script K ξ).desk.roomVia f).Pos →
      (P.script K ξ).desk.Cheap f (2 * √q.K) (toll b H q.K) ε) :
    False := by
  let : LinearOrder (Places b × K) := by
    classical exact linearOrderOfSTO WellOrderingRel
  have sr : 0 < √(rows b) := Real.sqrt_pos_of_pos
    (hR ▸ (zero_lt_one.trans_le (hq.hK.trans hq.k_le)))
  obtain ⟨X,F,p,m,hX,range,lift,loss,cost,sign,rms',width⟩ := seed
  obtain ⟨ξ, small⟩ := upper.bound hw hf hr hq hδ hR hk hb ht hp hX (F := F)
    (by rwa [hR]) lift loss sign (by rw [hR]; exact rms'.trans hm)
  rw [hR] at small
  have ok := Script.ready_desk _ (P.ready_script K ξ hp.ready) hw
  have pos := desk_pos (f := f) (P.script K ξ) (fun i => by rw [hr]; exact hp.pos _)
  have bit := (bitCost_repeat F range.l2 p K).trans
    (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _))
  have lower := HasDeskWidth.bound hf ok pos range.l2 (loss.repeatK K) hX zero_le_one sr he
    (by
      rw [Fintype.card_prod, Nat.cast_mul, Real.sqrt_mul (by positivity), ← hk]
      unfold rows; exact le_of_eq (by ring))
    (le_trans (mul_le_mul_of_nonneg_left bit (by norm_num)) (by
      rw [Nat.card_eq_fintype_card, ← hk]
      unfold toll; exact le_of_eq (by ring)))
    (cheap ξ pos) (edgeCharge p m)
  apply not_le_of_gt small
  refine le_trans ?_ lower
  rw [le_sub_iff_add_le]
  refine le_trans ?_ width
  simp only [div_eq_mul_inv] at gap ⊢
  linarith only [mul_le_mul_of_nonneg_right gap sr.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right rms' he) sr.le]

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Matinee
