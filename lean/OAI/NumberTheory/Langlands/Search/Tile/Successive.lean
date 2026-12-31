module

public import OAI.NumberTheory.Langlands.Search.Tile.Funded
import OAI.NumberTheory.Langlands.Search.Tile.Prefix
import OAI.NumberTheory.Langlands.Search.Tile.Large.Ample

/-!
# Successive near-maximization

Within each axis, choose physical marker bids at standard scales,
each competing with every standard-scale option (at the then-current
frontier). Then take the actual search mesh at a later standard scale.
The earlier bids remain available there.

Iterate across axes; the later scales are picked inside the earlier.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open scoped BigOperators

namespace Successive
open Filter Function

variable {I : Type} (d : Setup I) {k : ℕ}
  {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  (w : ∀ i, World d.g (d.n i) (L i)) (J : ∀ i, Meter (L i))
  (c : ∀ i, Paints d.g (d.n i) k)
  (K : ∀ i, Kits d.g (d.n i) k) (a : Ax d.g)

local notation "zoom" i:arg j:arg => zoomAt (d.n i) a d.c j

abbrev ListSeq (k : ℕ) := ∀ i, Orders d.g (d.n i) k
abbrev BidSeq := ∀ i, Bid d.g (d.n i)

/-- A bid sequence, listed at a fixed scale and competitive across scales. -/
def Best (R : ListSeq d k) (m : Fin (k+1)) (v : BidSeq d) : Prop :=
  (∃ j, ∀ᶠ i in d.U.f, (v i).Listed (zoom i j)) ∧
  ∀ j, ∀ᶠ i in d.U.f, ∀ u : Bid d.g (d.n i), u.Listed (zoom i j) →
    (K i).score (w i) (J i) (c i) a (R i) m u ≤
      (K i).score (w i) (J i) (c i) a (R i) m (v i) + 1/k

variable {d w J c K a}

lemma Best.congr {R S : ListSeq d k} {m} {v v'}
    (h : Best d w J c K a R m v) (he : ∀ i t, t < m → R i t = S i t)
    (hv : ∀ i, v i = v' i) : Best d w J c K a S m v' := by
  rw [← funext hv]
  refine ⟨h.1,fun j => ?_⟩
  filter_upwards [h.2 j] with i hi u hu
  simpa only [Kits.score_congr _ _ _ .refl (he i)] using hi u hu

variable (d w J c K a) [NeZero k]

local instance : Nonempty Shape := ⟨⟨0,0,0⟩⟩

variable (bins : ∀ᶠ i in d.U.f, Nonempty (Bin (d.n i)))
include bins

lemma best (R : ListSeq d k) (m) : ∃ v, Best d w J c K a R m v := by
  refine near_max d.U (fun i => (K i).score (w i) (J i) (c i) a (R i) m)
    (fun j i u => Bid.Listed u (zoom i j)) ?_ ?_
    (one_div_pos.mpr (Nat.cast_pos.mpr (NeZero.pos k)))
  · filter_upwards [bins] with i hi u
    exact ⟨Kits.score_nonneg .., Kits.score_le ..⟩
  · filter_upwards [bins] with i hi
    let t : Menu (d.n i) := Classical.ofNonempty
    exact ⟨fun _ => (zoom i 0).shape (t.stamp a),fun _ => ⟨t,rfl⟩⟩

lemma orders : ∃ R : ListSeq d k, ∀ m, Best d w J c K a R m (fun i => R i m) := by
  apply prefix_exists (fun R m => Best d w J c K a R m (fun i => R i m))
  intro R m
  obtain ⟨v,hv⟩ := best d w J c K a bins R m
  let S : ListSeq d k := fun i => update (R i) m (v i)
  have e i t (ht : t < m) : R i t = S i t := (update_of_ne ht.ne _ _).symm
  exact ⟨S,hv.congr e (fun _ => by simp [S]),
    fun t ht h => h.congr (fun i r hr => e _ _ (hr.trans ht)) (fun _ => e _ _ ht)⟩

variable (ce : ∀ i, (w i).c = d.c)
include ce

lemma axis :
    ∀ᶠ j in UFrame.omega.f, ∀ᶠ i in d.U.f, ∃ K' : Kits d.g (d.n i) k,
      Agree a.val (K i) K' ∧ K'.Funded (w i) (J i) (c i) a j := by
  obtain ⟨R,h⟩ := orders d w J c K a bins
  choose js listing using fun m => (h m).1
  have later : ∀ᶠ j in UFrame.omega.f, ∀ m, js m < j :=
    UFrame.omega_le_atTop (eventually_all.mpr fun m => eventually_gt_atTop _)
  filter_upwards [later] with j hj
  have greedy : ∀ᶠ i in d.U.f, (K i).Greedy (w i) (J i) (c i) a (R i) (zoom i j) :=
    eventually_all.mpr fun m => (h m).2 j
  filter_upwards [eventually_all.mpr listing, greedy,
    d.n_top.eventually (Large.staff a d.c_pos js j hj)] with i li gr staff
  obtain ⟨k',he,ok,f,r⟩ := staff (R i) li
  let K' := update (K i) a k'
  have eq : K' a = k' := update_self ..
  have agree : Agree a.val (K i) K' := (Agree.update _ _).symm
  refine ⟨K',agree,?_⟩
  constructor <;> rw [eq]
  · rw [ce,he]
  · rwa [ce]
  · exact f
  · exact ⟨R i,r,he.symm ▸ gr.congr agree⟩

omit bins ce in
local instance (g n k : ℕ) (a : Ax g) : Nonempty (Kit g n k a) :=
  ⟨⟨⟨0,0⟩,fun _ => ⟨fun _ => .full⟩⟩⟩

lemma funded : ∀ᶠ x in d.W.f,
    ∃ K : Kits d.g (d.n x.2) k, ∀ a,
      K.Funded (w x.2) (J x.2) (c x.2) a (x.1 a) := by
  let P (K : ∀ i, Kits d.g (d.n i) k) (a : Ax d.g) (j : ℕ) :=
    ∀ᶠ i in d.U.f, (K i).Funded (w i) (J i) (c i) a j
  have h : ∀ᶠ js in (scales (d.g+1)).f, ∃ K, ∀ a, P K a (js a) := by
    apply prefix_scales
    intro K a
    filter_upwards [axis d w J c K a bins ce] with j hj
    obtain ⟨K',h⟩ := d.U.eventually_exists.mp hj
    refine ⟨K',h.mono (fun _ e => e.2),?_⟩
    intro b hb l hl
    exact (h.and hl).mono fun _ e => e.2.congr (e.1.1.mono hb)
  rw [d.eventually_W]
  filter_upwards [h] with js hjs
  obtain ⟨K,hK⟩ := hjs
  exact d.U.eventually_exists.mpr ⟨K,eventually_all.mpr hK⟩

end Successive
end OAI.NumberTheory.Langlands.Search.Tile
