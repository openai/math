module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Extension.BridgeCore
public import OAI.NumberTheory.Langlands.Stock.Step

/-!
# Stepping an extension

Transport spectators through ultraproduct steps, including the comparison
with passive wires and preservation of support.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Extension
open scoped Ac

variable {I : Type} {M : Ac} [Tensor M]
  [Serre.Available.{0}] {S : Store} {W : Stock M S}
variable (U : UFrame I) (E : I → Extension W)

local notation "P" => U.ranked (fun _ => M)
local notation "Q" => U.ranked (fun _ => W.C)
local notation "R" => U.ranked (fun i => Stock.C (V (E i)))

@[implicit_reducible]
def ink : AF (Q).cat (R).cat :=
  (Q).sendFamily (R) _ _ (U.pass_ranked _ (fun i => (E i).scales))

theorem ink_scales : (ink U E).Scales 1 :=
  (Q).send_scales (R) _ (U.pass_ranked _ (fun i => (E i).scales))

theorem ink_map (X Y : (Q).cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (ink U E).map ((Q).map X Y f) =
    (R).map (ink U E X) (ink U E Y) (fun i => (E i).push.map (f i)) :=
  (Q).sendFamily_map (R) _ _ (U.pass_ranked _ (fun i => (E i).scales)) X Y f

variable {U E}
variable [Abel M] [Measured M] [TensorMeasured M]
variable {h : W.F.Scales 1}
  (s : Stock.Step U (fun _ => W) (fun _ => h))
  (t : Stock.Step U (fun i => (E i).V) (fun i => (E i).scale h))

/-- On objects the two functors are identical. To see the same is true on
morphisms, we need the roof principle for the rank ultraproduct. -/
def comparison : AI t.stock.F (s.stock.F.seq (ink U E)) where
  app _ := .refl _
  natural f := by
    refine (P).natural t.stock.F (s.stock.F.seq (ink U E)) (fun _ => aid _) ?_ f
    intro X Y g
    rw [Mor.seq_aid, Mor.aid_seq]
    change _ = (ink U E).map (s.stock.F.map _)
    rw [t.map, s.map, ink_map]
    rfl

theorem ink_passive_map {X Y : (P).cat} (f : Mor X Y) :
    (ink U E).map (s.stock.F.map f) = t.stock.F.map f := by
  have h := (comparison s t).natural f
  change _ ≫ₐ aid _ = aid _ ≫ₐ _ at h
  rw [Mor.seq_aid, Mor.aid_seq] at h
  exact h.symm

theorem ink_wl {Y Z : (P).cat} (X : (P).cat) (f : s.stock.arr Y Z) :
    (ink U E).map (s.stock.A.wl X f) = t.stock.A.wl X ((ink U E).map f) := by
  obtain ⟨g, rfl⟩ := s.map_surjective (s.stock.F Y) (s.stock.F Z) f
  erw [s.wl_map X Y Z, ink_map, ink_map, t.wl_map X Y Z]
  exact (R).map_congr _ _ (fun i => (E i).push_wl ..)

theorem ink_wr {X Y : (P).cat} (f : s.stock.arr X Y) (Z : (P).cat) :
    (ink U E).map (s.stock.A.wr f Z) = t.stock.A.wr ((ink U E).map f) Z := by
  obtain ⟨g, rfl⟩ := s.map_surjective (s.stock.F X) (s.stock.F Y) f
  erw [s.wr_map X Y Z, ink_map, ink_map, t.wr_map X Y Z]
  exact (R).map_congr _ _ (fun i => (E i).push_wr ..)

variable {r : I → S.Region} {X Y : (U.ranked (fun _ => M)).cat} {f : s.stock.arr X Y}

theorem ink_seed (hr : (U.store (fun _ => S)).Bank (U.cls r))
    (hs : s.stock.stored.Supports (U.cls r) f) :
    t.stock.stored.Supports (U.cls (fun i => (E i).seed (r i))) ((ink U E).map f) := by
  obtain ⟨g, hg, rfl⟩ := s.lift _ hr X Y f hs
  rw [ink_map]
  exact t.supports_map _ _ _ _
    (Filter.Eventually.of_forall fun i => (E i).supports_seed (hg i))

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Extension
