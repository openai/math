/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Hull

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena

open NSA Dynamo Tally

variable {G : Scale} {A : Arena G} {V : A.Obj}

namespace Pt

/-- Half squared distance to `Z` is d₁-Lipschitz in the box. -/
lemma d_half_lipschitz {X Y Z : V.Pt} {a}
    (hx : X.box a) (hy : Y.box a) (hz : Z.box a) :
    Y.d Z ^ 2 / 2 - X.d Z ^ 2 / 2 ≤ 2 * a * X.d₁ Y := by
  -- insert the meet. Sort both terms.
  let U := X ⊓ Y
  have h := X.d_sort U Z (V.const a)
  rw [inf_eq_right.mpr inf_le_left, sup_eq_left.mpr inf_le_left,
    inf_eq_left.mpr hz.2, sup_eq_right.mpr hz.2] at h
  have k := U.d_sort Y Z (V.const (-a))
  rw [inf_eq_left.mpr inf_le_right, sup_eq_right.mpr inf_le_right,
    inf_eq_right.mpr hz.1, sup_eq_left.mpr hz.1] at k
  have close :
      U.d (V.const a)^2/2 - X.d (V.const a)^2/2
      + (Y.d (V.const (-a))^2/2 - U.d (V.const (-a))^2/2) ≤ 2 * a * X.d₁ Y := by
    unfold U
    flat X Y using hx,hy
    cash
  cash

end Pt

variable [A.BoxCompact]

namespace Loss

lemma slope_l1 (L : Loss V) (w) {Z : Pin → V.Pt} {b}
    (box : ∀ p, (Z p).box b) (nn : 0 ≤ b) (Y : V.Pt) :
    L (L.prox w Z) - L Y ≤ 2*b*(L.prox w Z).d₁ Y := by
  let X := L.prox w Z
  have hx := (L.stable w).box Z box
  calc
    _ ≤ L X - L (Y.clip b) := sub_le_sub_left (L.clip Y b) _
    _ ≤ fid w Z (Y.clip b) - fid w Z X := by cash [L.prox_le w Z (Y.clip b)]
    _ ≤ 2*b*X.d₁ (Y.clip b) := by
      unfold fid
      focus_sum
      exact fun p => Pt.d_half_lipschitz hx (Y.clip_box nn) (box p)
    _ ≤ _ := by
      have d := X.d₁_clip Y b
      rw [hx.clip] at d
      exact mul_le_mul_of_nonneg_left d (by cash)

/-- Slope bound going down to lesser flags. -/
def Tight (L : Loss V) (a : G.R) (X : V.Pt) : Prop :=
  ∀ Y, Y ≤ X → L X - L Y ≤ a * (X.tr - Y.tr)

lemma tight_prox (L : Loss V) (w) {Z : Pin → V.Pt} {b}
    (box : ∀ p, (Z p).box b) (nn : 0 ≤ b) : L.Tight (2*b) (L.prox w Z) := by
  intro Y le
  have : (L.prox w Z).d₁ Y = (L.prox w Z).tr - Y.tr := by
    flat (L.prox w Z) Y using le; cash
  rw [← this]; exact L.slope_l1 w box nn Y

variable {L : Loss V} {a : G.R} {X : V.Pt}

omit [A.BoxCompact] in
lemma Tight.image (h : L.Tight a X) (i : V.Aut)
    (c : ∀ Z, L (i Z) = L Z) : L.Tight a (i X) := by
  intro Y
  obtain ⟨Y,rfl⟩ := i.bijective.2 Y
  rw [i.le_iff, c, c, i.tr, i.tr]
  exact h Y

omit [A.BoxCompact] in
lemma Tight.expand (h : L.Tight a X) (Y : V.Pt) :
    L (X ⊔ Y) - L Y ≤ a * ((X ⊔ Y).tr - Y.tr) := by
  cash [h (X ⊓ Y) inf_le_left, L.sort X Y, X.tr_inf_add_tr_sup Y]

private lemma minimum {f : V.Pt → G.R} (hf : ∀ (J : NSA.Obj.{3}) (u : J → V.Pt), Richly u → Penalty (fun j => f (u j)))
    {Y : V.Pt} (le : Y ≤ X) :
    ∃ Z, Y ≤ Z ∧ Z ≤ X ∧ ∀ U, Y ≤ U → U ≤ X → f Z ≤ f U := by
  obtain ⟨x,_,hx⟩ := X.exists_box
  obtain ⟨y,_,hy⟩ := Y.exists_box
  obtain ⟨z,_,hz⟩ := (stocked_box (fun _ : fixed Unit => V) (fun _ => max x y)
    (by legal) (by legal) (fun _ => by cash)).min
      (fun _ U => f ((U.val ⊓ X) ⊔ Y)) (fun J _ _ u ru => hf J _ (by rich))
  refine ⟨((z (std ())).val ⊓ X) ⊔ Y, le_sup_right, sup_le inf_le_right le, fun U hu ku => ?_⟩
  have hu' : U.box (max x y) :=
    ⟨(hy.mono (le_max_right _ _)).1.trans hu, ku.trans (hx.mono (le_max_left _ _)).2⟩
  simpa [inf_eq_left.mpr ku,sup_eq_left.mpr hu] using hz (std ()) ⟨U,hu'⟩

/-- Plünnecke estimate: downward slope tightness preserved under arbitrary
joins (that exist). Applied in particular to hulls of translates.
-/
lemma tight_join {s : Set V.Pt} (lub : IsLUB s X) (h : ∀ W ∈ s, L.Tight a W) :
    L.Tight a X := by
  intro Y le
  apply le_by_small (X.tr - Y.tr)
  intro t pos _
  obtain ⟨Z,l,r,m⟩ := minimum (f := fun U => L U - (a+t)*U.tr) (by rich) le
  have e : X ≤ Z := by
    apply lub.2
    intro W hw
    have i := m (W ⊔ Z) (l.trans le_sup_right) (sup_le (lub.1 hw) r)
    have b : (W ⊔ Z).tr ≤ Z.tr := by cash [(h W hw).expand Z]
    exact le_sup_left.trans (Pt.eq_of_le_of_tr_ge le_sup_right b).ge
  have eq := e.antisymm r; subst Z
  cash [m Y le_rfl le]

lemma tight_hull {I : NSA.Obj.{0}} [G.Small I] [Nonempty I] {x : I → V.Pt}
    (lx : Legal x) (h : ∀ i, L.Tight a (x i)) : L.Tight a (Pt.hull x) :=
  tight_join (Pt.hull_spec lx) (Set.forall_mem_range.mpr h)

end Loss
end OAI.NumberTheory.RankCircuits.Arena
