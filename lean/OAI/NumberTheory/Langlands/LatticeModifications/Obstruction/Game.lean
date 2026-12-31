module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Page
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Show
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Bound

/-!
# Reading experiment on every tuple of corners
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

open CategoryTheory.Langlands

open Recording Block
open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D] [Abel C] [Abel D] [Abel M] [Measured D]
    {W : Backstage C M} {f : TFun C D}
    {J L : Type} [Fintype J] [Fintype L] [LinearOrder L]
    {B : Book M J L} {q : Params} {P : Reader W J L} {t : Tally L}

-- As for len_tAll.
omit [Abel C] in
lemma wt_all (f : TFun C D) [TensorMeasured D] {I : Type} [Fintype I] (X : I → C) :
    wt f (tAll X) = ∏ i, wt f (X i) := by
  have aux (s : Shape) (X : s.pos → C) : wt f (s.eval X) = ∏ i, wt f (X i) := by
    induction s with
    | one =>
      change wt f (tUnit C) = ∏ i : Empty, wt f (X i)
      simp [wt_unit]
    | leaf =>
      change wt f (X ()) = ∏ i : Unit, wt f (X i)
      simp
    | pair s t ih jh =>
      rw [Shape.eval_pair, wt_tensor, ih, jh]
      exact (Fintype.prod_sum_type (fun i => wt f (X i))).symm
  exact (aux ..).trans ((tAll.index I).prod_comp (fun i => wt f (X i)))

variable {S I K : Type} [Finite S] [Fintype I] [Fintype K]
    [LengthComplete D]
    {X : S → C} {π : S → Equiv.Perm I}
    {F : Score (Sb (bipro fun s => f (X s)))}
    {m : I → I → ℝ}


abbrev twists (K : Type) (π : S → Equiv.Perm I) (s : S) : Equiv.Perm (I × K) :=
  (π s).prodCongr (Equiv.refl K)

structure Game (B : Book M J L) (q : Params) (P : Reader W J L) (t : Tally L)
    (π : S → Equiv.Perm I) (F : Score (Sb (bipro fun s => f (X s)))) (m : I → I → ℝ)
    (K : Type) [Fintype K] : Prop extends Booked f B q P t where
  hI : q.R = Fintype.card I
  hK : q.K = Fintype.card K
  live : 0 < len D (bipro fun s => f (X s))
  range : F.InRange (-√q.R) (√q.R)
  lift : ∀ u, ∃ x, f.biproCut x = F.ge u
  loss : EventLoss F π 1
  hm : ∀ i j, |m i j| = 1
  rms_le : Score.chargeRms (fun s => f (X s)) (target q.R π m) ≤ q.H

namespace Game

variable (g : Game B q P t π F m K)

local notation "N" => I × K
local notation "T" => P.script K
local notation "p" => twists K π
local notation:max "Z" ξ:max => trays f (P.script K ξ) X (twists K π)

include g

lemma scene (ξ : I → J → Bool) (l : N → L) : Scene f B q (T ξ) l :=
  ⟨g.toRegime, P.ready_script K ξ g.pages.ready, fun i => g.works (ξ i.1) (l i)⟩

def sectors (g : Game B q P t π F m K) : FinLaw S :=
  letI := Fintype.ofFinite S
  .ofFintype _ (bipro.share_nonneg _) (bipro.sum_share g.live)

section

variable (ξ : I → J → Bool)

omit g [Abel C] [Abel M] [Fintype J] [Fintype L] [LinearOrder L]
  [Fintype I] [Fintype K] [LengthComplete D] in
lemma pair (i : N) :
    wt f ((T ξ).desk.pair i) = activeWt f W (W.act (P.left (ξ i.1)) P.right) :=
  (wt_iso f (W.over ..)).symm

lemma pair_pos (i : N) : 0 < wt f ((T ξ).desk.pair i) :=
  (pair (P := P) (f := f) ξ i).symm ▸ g.pages.pos (ξ i.1)

lemma slot (l : N → L) (i : N) :
    wt f ((T ξ).desk.cell l i) = wt f ((T ξ).desk.pair i) * g.stat.law (l i) := by
  rw [mul_comm, pair]
  exact g.pages.rank (ξ _) (l i)

lemma slot_pos {l : N → L} (hl : l ∈ (g.stat.iid N).support) (i : N) :
    0 < wt f ((T ξ).desk.cell l i) := by
  rw [g.slot]
  exact mul_pos (g.pair_pos ξ i) (g.stat.law.pos ((FinLaw.mem_support_pi ..).mp hl i))

lemma iid (l : N → L) :
    ∏ i, wt f ((T ξ).desk.cell l i) / wt f ((T ξ).desk.pair i) =
      g.stat.iid N l := by
  rw [Stats.iid, FinLaw.pi_apply]
  exact Finset.prod_congr rfl fun i _ => by
    rw [g.slot, mul_div_cancel_left₀ _ (g.pair_pos ξ i).ne']

lemma pairs : 0 < ∏ i, wt f ((T ξ).desk.pair i) :=
  Finset.prod_pos fun i _ => g.pair_pos ξ i

variable [TensorMeasured D]

lemma mass (l : N → L) (s : S) :
    len D (Z ξ l s).out =
      len D (f (X s)) * ((∏ i, wt f ((T ξ).desk.pair i)) * g.stat.iid N l) := by
  change wt f (X s ⊗ₒ tAll ((T ξ).desk.cell l)) = _
  rw [wt_tensor, wt_all, Stats.iid, FinLaw.pi_apply, ← Finset.prod_mul_distrib]
  exact congrArg (wt f (X s) * ·) (Finset.prod_congr rfl fun i _ => g.slot ξ l i)

lemma mass_all (l : N → L) :
    len D (sum (Z ξ l)).out = len D (bipro fun s => f (X s)) *
      ((∏ i, wt f ((T ξ).desk.pair i)) * g.stat.iid N l) := by
  let := Fintype.ofFinite S
  change len D (bipro fun s => (Z ξ l s).out) = _
  rw [len_add.sum_obj, len_add.sum_obj, Finset.sum_mul]
  exact Finset.sum_congr rfl fun s _ => g.mass ξ l s

lemma shares {l : N → L} (hl : l ∈ (g.stat.iid N).support) :
    bipro.share (fun s => (Z ξ l s).out) = ⇑g.sectors := by
  funext s
  change len D (Z ξ l s).out / len D (sum (Z ξ l)).out =
    len D (f (X s)) / len D (bipro fun s => f (X s))
  rw [g.mass, g.mass_all,
    mul_div_mul_right _ _ (mul_pos (g.pairs ξ) ((g.stat.iid N).pos hl)).ne']

lemma small {l : N → L} (hl : l ∈ (g.stat.iid N).support) :
    Score.chargeRms (fun s => (Z ξ l s).out) (target q.R π m) ≤ q.H := by
  rw [rms _ (g.shares ξ hl).symm,
    ← rms (X := fun s => f (X s)) g.sectors rfl]
  exact g.rms_le

variable [TensorExact C]

lemma steady (l : N → L) :
    (sum (Z ξ l)).Steady (B.resting q) q.R (g.stat.σ l) (g.stat.V l) :=
  panel_steady X p g.toRegime (μ := fun i => g.stat.μ (l i))
    (v := fun i => g.stat.cost (l i)) (fun i => g.rests (ξ i.1) (l i))

attribute [local instance] slotDec

lemma init [LinearOrder (I × K)] [CanRead] [HasReveals] (c : Cell f) :
    0 ≤ (g.stat.iid N).expect fun l =>
      (sum (Z ξ l)).bid B q ((T ξ).desk.run f p F l) c := by
  refine opening (T ξ) X p g.toRegime (P.ready_script K ξ g.pages.ready) g.off
    (fun l => (g.scene ξ l).works_all X p) g.lift ?_ _
    (mul_pos g.live (g.pairs ξ)) ?_ c
  · exact fun l =>
      ((g.scene ξ l).range g.range ([] : List (Reveal S I)) p).bounded
  · intro l
    rw [mul_assoc]
    exact g.mass_all ξ l

end
end Game

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
