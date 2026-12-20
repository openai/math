module

public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Shrink
public import OAI.NumberTheory.RankCircuits.Flags.Near

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Loss

open NSA Growth Dynamo Tally

set_option synthInstance.maxSize 4096

variable {g G : Scale} {A : Arena G} {V : A.Obj}
  {S : Set V.Aut} {L M N : Loss V} {X Y : V.Pt}

/-- Abstract expansion: moving upward and preserving properties closed under
translates and joins. -/
structure Expand (S : Set V.Aut) (X Y : V.Pt) : Prop where
  le : X ≤ Y
  keep (P : V.Pt → Prop)
    (move : ∀ i ∈ S, ∀ Z, P Z → P (i Z))
    (join : ∀ s : Set V.Pt, s.Nonempty → (∀ Z ∈ s, P Z) → ∀ Z, IsLUB s Z → P Z) :
    P X → P Y

/-- Expansion with negligible trace gain. -/
structure Rise (g : Scale) (S : Set V.Aut) (X Y : V.Pt) : Prop extends Expand S X Y where
  tiny : g.Tiny (Y.tr - X.tr).val

namespace Expand

theorem refl : Expand S X X :=
  ⟨le_rfl,fun _ _ _ h => h⟩

theorem trans {Z} (h : Expand S X Y) (k : Expand S Y Z) : Expand S X Z :=
  ⟨h.le.trans k.le,fun P m j hp => k.keep P m j (h.keep P m j hp)⟩

theorem tr (h : Expand S X Y) : X.tr ≤ Y.tr :=
  Pt.tr_mono h.le

theorem box (h : Expand S X Y) {b} : X.box b → Y.box b :=
  h.keep (fun Z => Z.box b) (fun i _ Z => (i.box Z b).mpr) (by
    rintro s ⟨W,hw⟩ p Z hz
    exact ⟨(p W hw).1.trans (hz.1 hw), hz.2 (fun _ w => (p _ w).2)⟩)

theorem fixed (h : Expand S X Y) (i : V.Aut) (c : ∀ j ∈ S, Commute i j) :
    i X = X → i Y = Y := by
  apply h.keep
  · intro j hj Z e
    change (i*j) Z = _
    rw [(c j hj).eq]
    exact congrArg j e
  · intro s _ p Z hz
    suffices Z ≤ i Z from (Pt.eq_of_le_of_tr_ge this (i.tr Z).le).symm
    exact hz.2 fun W hw => (p W hw).ge.trans ((i.le_iff ..).mpr (hz.1 hw))

variable [A.BoxCompact]

theorem tight (h : Expand S X Y) (c : ∀ i ∈ S, ∀ Z, L (i Z) = L Z) {b} :
    L.Tight b X → L.Tight b Y :=
  h.keep _ (fun i hi _ p => p.image i (c i hi)) (fun _ _ p _ hz => tight_join hz p)

theorem hull {I : NSA.Obj.{0}} [G.Small I] [Nonempty I] (f : I → V.Aut)
    (move : ∀ i, f i ∈ S) (id : ∃ i, f i = 1)
    (lf : Legal f := by legal) :
    Expand S X (Pt.hull (fun i => f i X)) := by
  obtain ⟨i,hi⟩ := id
  have j := Pt.hull_spec (x := fun i => f i X) (by legal)
  exact ⟨j.1 ⟨i, by beta_reduce; rw [hi]; rfl⟩, fun _ t u hp =>
    u _ (Set.range_nonempty _) (Set.forall_mem_range.mpr fun i => t _ (move i) _ hp) _ j⟩

end Expand

namespace Rise

theorem refl : Rise g S X X :=
  ⟨.refl,by rtrop⟩

theorem trans {Z} (h : Rise g S X Y) (k : Rise g S Y Z) : Rise g S X Z :=
  ⟨h.toExpand.trans k.toExpand, by rtrop only [h.tiny,k.tiny]⟩

theorem near (h : Rise g S X Y) {b} (hx : X.box b) (m : g.Mod b.val) : X.Near g Y := by
  have hy : Y.box b := h.box hx
  have le : X ≤ Y := h.le
  have : X.d Y ^ 2 ≤ 2*b*(Y.tr-X.tr) := by
    flat X Y using hx,hy,le
    cash
  rtrop [h.tiny]

end Rise

end OAI.NumberTheory.RankCircuits.Arena.Loss
