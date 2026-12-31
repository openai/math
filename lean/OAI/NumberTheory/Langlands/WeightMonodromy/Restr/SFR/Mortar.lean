module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Chips
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Shape
import OAI.NumberTheory.Langlands.BandGrid
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Win.WinLaw

/-!
Paste emission ranges on thin masks into a grain.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {C : Ac} [Abel C] {V A G : Type}
variable {ι : Type}

theorem sb_finset_le [Measured C] {X : C} (t : Finset ι) (U : ι → Sb X) :
    (len C).sb (t.sup U) ≤ ∑ i ∈ t, (len C).sb (U i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact ((len C).sb_sup_le ..).trans (add_le_add le_rfl ih)

theorem sup_sigma [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)]
    {L : Type*} [SemilatticeSup L] [OrderBot L] (f : (Σ i, κ i) → L) :
    Finset.univ.sup f = Finset.univ.sup fun i => Finset.univ.sup fun j => f ⟨i,j⟩ := by
  apply eq_of_forall_ge_iff
  simp [Sigma.forall]

variable (P : PlaceDiagram C (Option A) G) (W : World V (Option A) G) (v : V)

def spot (x : Option A → ℝ) : Grain G (P.slab x) :=
  fun w J a b => ((P.emit (W.hub v x) w J x).seg a b).range

def mortar (x : Option A → ℝ) : Grain G (P.slab x) :=
  fun w J a b => Finset.univ.sup fun i => spot P W v x w (Chips.part J i) a b

variable [Fintype A] [Measured C]

structure Cast (s : Site A G) : Prop where
  basic : P.Basic W v s.n
  ordinary : P.Ordinary W v s.n
  span : W.span = 1/10
  addr : W.addr v = s.addr.map some
  L : W.L v = s.L
  frob : W.frob v = s.frob
  site : s.Regular

namespace Cast

variable {P W v} {s : Site A G} {x : Option A → ℝ}
  {w : ℝ} {J K : Band G}
  (R : Cast P W v s)
include R

theorem short (h : Thin J) : W.Short J := by rwa [World.Short, R.span]

theorem hub (x) : W.hub v x = s.here x := by
  rw [World.hub, R.addr, Site.here]
  cases s.addr <;> rfl

theorem sheet {ι : Type} [Fintype ι] {J : ι → Band G} (h : s.Sheet J) : W.Sheet v J := by
  rwa [World.Sheet, R.L, R.frob]

theorem pair (h : s.Pair J K) : W.Pair v J K := by
  rwa [World.Pair, R.L, R.frob]

variable (hx : 0 ≤ width x) (hw : 0 ≤ w)
include hx hw

private theorem send {u} (hu : w ≤ u) (h : J ≤ K) (hk : Thin K) (a b) :
    ((P.emit (W.hub v x) u K x).seg a b).push
      ((P.send (W.hub v x) w J (W.hub v x) u K).seg a b).range = spot P W v x w J a b := by
  rw [← Mor.range_seq, ← Mor.seg_seq,
    R.basic.send_emit hx le_rfl le_rfl hw hu h (R.short hk)]
  rfl

private theorem spot_cover [Fintype ι] (hj : Thin J) (K : ι → Band G)
    (eq : Finset.univ.sup K = J) (a b) :
    spot P W v x w J a b = Finset.univ.sup fun i => spot P W v x w (K i) a b := by
  have le (i) : K i ≤ J := eq ▸ Finset.le_sup (Finset.mem_univ i)
  unfold spot
  rw [← Mor.push_top, ← R.ordinary.cover (W.hub v x) hw (R.short hj) K eq, push_finset]
  exact Finset.sup_congr rfl fun i _ => R.send hx hw le_rfl (le i) hj _ _

theorem to_family [Fintype ι] {u} (hu : w ≤ u)
    (K : ι → Band G) (hk : ∀ i, Thin (K i))
    (le : J ≤ Finset.univ.sup K) (a b) :
    mortar P W v x w J a b ≤ Finset.univ.sup fun i => spot P W v x u (K i) a b := by
  refine Finset.sup_le fun j _ => ?_
  rw [R.spot_cover hx hw (Chips.thin J j) (fun i => Chips.part J j ⊓ K i)]
  · refine Finset.sup_mono_fun fun i _ => ?_
    rw [← R.send hx hw hu inf_le_right (hk i)]
    exact Mor.push_le_range ..
  · rw [← Finset.sup_inf_distrib_left]
    exact inf_eq_left.mpr ((Chips.le J j).trans le)

theorem mono {u} (hu : w ≤ u) (le : J ≤ K) (a b) :
    mortar P W v x w J a b ≤ mortar P W v x u K a b :=
  R.to_family hx hw hu _ (Chips.thin K) (by rwa [Chips.cover]) a b

theorem thin (hj : Thin J) (a b) :
    mortar P W v x w J a b = spot P W v x w J a b :=
  (R.spot_cover hx hw hj _ (Chips.cover J) a b).symm

theorem cover [Fintype ι] (K : ι → Band G) (eq : Finset.univ.sup K = J) (a b) :
    (Finset.univ.sup fun i => mortar P W v x w (K i) a b) = mortar P W v x w J a b := by
  apply le_antisymm
  · exact Finset.sup_le fun i hi => R.mono hx hw le_rfl ((Finset.le_sup hi).trans eq.le) a b
  let flat (z : Σ i, Chips.Index (K i)) := Chips.part (K z.1) z.2
  have le : J ≤ Finset.univ.sup flat := by
    simp only [sup_sigma, flat, Chips.cover, eq, le_rfl]
  have h := R.to_family hx hw le_rfl flat (fun _ => Chips.thin ..) le a b
  rw [sup_sigma] at h
  exact h

omit hx in
theorem cap [Finite G] (J) {a b} (ab : a ≤ b) :
    (len C).sb (mortar P W v x w J a b) ≤ (b-a)*(s.n*mass w J) := by
  apply (sb_finset_le ..).trans
  have m := mass_cover _ (Chips.disj J) w
  rw [Chips.cover] at m
  rw [m, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← (R.basic.jet (W.hub v x) hw (R.short (Chips.thin J i))).len ab]
  exact (len C).rk_le_src _

omit R hx hw [Measured C] [Fintype A] in
theorem mortar_isSub (J) : Win.IsSub (P.slab x) (mortar P W v x w J) := by
  intro a b c d ac bd
  rw [mortar, mortar, push_finset]
  refine Finset.sup_mono_fun fun i _ => ?_
  rw [spot, ← Mor.range_seq, ← Mor.seg_nat _ ac bd]
  exact Mor.range_seq_le ..

omit hx in
theorem upper (J) {a b c} (ab : a ≤ b) :
    ((P.slab x).ch a c b c).push (mortar P W v x w J a c) = mortar P W v x w J b c := by
  rw [mortar, mortar, push_finset]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [spot, ← Mor.range_seq, ← Mor.seg_nat _ ab le_rfl]
  exact ((R.basic.jet _ hw (R.short (Chips.thin J i))).toExact.epic ab c).range_seq _

end Cast
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
