module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Escort
import OAI.Combinatorics.Langlands.GapSup

/-!
# Joint seat density

At each eligible sigil across any finite family of banner seats,
if each escorted stamp is found to occupy the paying ribbon up
to rank gap zero, then **before** specializing, the join of all
banners is the rank limit of the join of any sufficiently many
stamps per banner. No exchange of reduction and sup.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open Combinatorics.Langlands


open Filter Supply KH Filigree

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop}
  {I : Type} {U : UFrame I}
  {W : WireSys B.N}


open scoped _root_.Topology
section

variable {I' : Type} {C : I' → Type} [∀ i, Lattice (C i)] [∀ i, Ranked (C i)]
  [∀ i, OrderBot (C i)] {unit : I' → ℝ} {u : Filter I'}
  {α : Type} (L : Finset α)

private theorem sum_bound {g : I' → ℝ} {f : α → I' → ℝ}
    (pos : ∀ i, 0 < unit i)
    (nn : ∀ i, 0 ≤ g i)
    (le : ∀ i, g i ≤ ∑ j ∈ L, f j i)
    (h : ∀ j ∈ L, Tendsto (fun i => f j i / unit i) u (𝓝 0)) :
    Tendsto (fun i => g i / unit i) u (𝓝 0) := by
  have t := tendsto_finsetSum L h
  simp only [Finset.sum_const_zero, ←Finset.sum_div] at t
  exact squeeze_zero (fun i => div_nonneg (nn i) (pos i).le)
    (fun i => div_le_div_of_nonneg_right (le i) (pos i).le) t

theorem tending_sup {f g : α → ∀ i, C i}
    (pos : ∀ i, 0 < unit i)
    (h : ∀ j, Tendsto (fun i => gap (f j i) (g j i) / unit i) u (𝓝 0)) :
    Tendsto (fun i =>
      gap (L.sup fun j => f j i) (L.sup fun j => g j i) / unit i) u (𝓝 0) :=
  sum_bound L pos (fun _ => gap_nonneg ..) (fun _ => gap_sup L _ _) (fun j _ => h j)


theorem tended_by {f : α → ∀ i, C i} {g : ∀ i, C i}
    (pos : ∀ i, 0 < unit i)
    (upper : ∀ j, Tendsto (fun i => gap (f j i) (g i) / unit i) u (𝓝 0)) :
    Tendsto (fun i => gap (L.sup fun j => f j i) (g i) / unit i) u (𝓝 0) :=
  sum_bound L pos (fun _ => gap_nonneg ..) (fun _ => gap_sup_left L _ _) (fun j _ => upper j)

theorem tending_to {f : α → ∀ i, C i} {g : ∀ i, C i}
    {β : Type} {v : Filter β} (J : β → Finset α) (high : ∀ L, ∀ᶠ b in v, L ⊆ J b)
    (pos : ∀ i, 0 < unit i)
    (lower : ∀ ε : ℝ, 0 < ε → ∃ L : Finset α,
      ∀ᶠ i in u, gap (g i) (L.sup fun j => f j i) ≤ ε * unit i) :
    Tendsto (fun x => gap (g x.2) ((J x.1).sup fun j => f j x.2) / unit x.2)
      (v.curry u) (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · exact fun _ lt => .of_forall fun x => lt.trans_le
      (div_nonneg (gap_nonneg ..) (pos x.2).le)
  intro ε he
  obtain ⟨L,h⟩ := lower _ (half_pos he)
  rw [eventually_curry_iff]
  filter_upwards [high L] with b hb
  filter_upwards [h] with i hi
  exact lt_of_le_of_lt ((div_le_iff₀ (pos i)).mpr
    ((gap_anti_right (Finset.sup_mono hb) _).trans hi)) (half_lt_self he)

private theorem tending_joint (M : α → Type)
    (f : α → ∀ i, C i) (g : ∀ j, M j → ∀ i, C i)
    (pos : ∀ i, 0 < unit i)
    (up : ∀ j m,
      Tendsto (fun i => gap (g j m i) (f j i) / unit i) u (𝓝 0))
    (lo : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ L : Finset (M j), ∀ᶠ i in u,
      gap (f j i) (L.sup fun m => g j m i) ≤ ε * unit i) :
    Tendsto (fun x : (∀ j, Finset (M j)) × I' =>
      rdist (L.sup fun j => f j x.2) (L.sup fun j => (x.1 j).sup fun m => g j m x.2) / unit x.2)
      (atTop.curry u) (𝓝 0) := by
  classical
  simp only [rdist,add_div]
  rw [←add_zero (0:ℝ)]
  refine Tendsto.add ?_ ?_
  · refine tending_sup L (fun x => pos x.2) (fun j => ?_)
    refine tending_to (fun J : ∀ j, Finset (M j) => J j) ?_ pos (lo j)
    intro J
    let m₀ : ∀ j, Finset (M j) := Function.update (fun _ => ∅) j J
    filter_upwards [eventually_ge_atTop m₀] with J' h
    simpa only [m₀,Function.update_self] using h j
  · intro s hs
    rw [mem_map,mem_curry_iff]
    refine Eventually.of_forall fun J => ?_
    have t : Tendsto (fun i =>
        gap (L.sup fun j => (J j).sup fun m => g j m i) (L.sup fun j => f j i) / unit i)
        u (𝓝 0) :=
      tending_sup L pos (fun j => tended_by _ pos (up j))
    exact t hs

end

variable {α : Type} [Fintype α]

/-- Joint density through any banners reaching at each stamp and
covered through some lists. Issued even before specializing; for a
simultaneous visit use this conclusion per row, with shared plank of
stamps. This gives actual compatibility of rank approximations. -/
theorem joint_density {b : α → Banner B S W} {y : ℚ}
    {w : I → Sigils} {unit : I → ℝ} (pos : ∀ i, 0 < unit i)
    (paid : ∀ j m, Tendsto (fun i =>
      gap ((b j).stamp m y (w i)) ((b j).opal y (w i)) / unit i) U.f (𝓝 0))
    (cover : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ L, ∀ᶠ i in U.f,
      gap ((b j).opal y (w i)) ((b j).ink L y (w i)) ≤ ε * unit i) :
    Tendsto (fun x => rdist (raise b y (w x.2)) (ink b x.1 y (w x.2)) / unit x.2)
      (atTop.curry U.f) (𝓝 0) := by
  simp only [raise,ink,Finset.sup_apply]
  exact tending_joint Finset.univ (fun j => (b j).M)
    (fun j i => (b j).opal y (w i))
    (fun j m i => (b j).stamp m y (w i)) pos paid cover

variable {M : Type} {V : WireSys B.N}

lemma visit_sup (L : Finset M) (f : M → B.Opals S W) (e : W.Emb V) :
    (L.sup f).visit e = L.sup fun j => (f j).visit e := by
  funext y w
  simp only [Backdrop.Opals.visit, Finset.sup_apply]
  classical
  induction L using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty,Finset.sup_empty]
    exact e.app_bot
  | @insert m L _ ih =>
    rw [Finset.sup_insert,Finset.sup_insert,e.app_sup,ih]

lemma visit_ink (b : Banner B S W) (L : Finset b.M) (e : W.Emb V) :
    (b.ink L).visit e = L.sup fun j => (b.stamp j).visit e := by
  rw [←visit_sup]
  exact congrArg (fun x : B.Opals S W => x.visit e)
    (by funext y w; simp only [Banner.ink,Finset.sup_apply])

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
