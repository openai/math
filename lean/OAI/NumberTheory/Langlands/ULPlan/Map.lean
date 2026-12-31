module

public import OAI.NumberTheory.Langlands.CatLimit

/-! # Raw maps in a measured ultralimit -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped Ac ENNReal Topology

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C)
variable [Serre.Available.{max u v}]
variable (X Y Z : P.cat)

theorem map_congr {f g : ∀ i, Mor (X.rep i) (Y.rep i)} (h : ∀ i, f i = g i) :
    P.map X Y f = P.map X Y g :=
  congrArg _ (funext h)

@[simp] theorem map_zero :
    P.map X Y (fun _ => 0) = 0 :=
  P.q.map_zero _ _

@[simp] theorem map_zero' : P.map X Y 0 = 0 := P.map_zero X Y

@[simp] theorem map_aid :
    P.map X X (fun i => aid (X.rep i)) = aid X := rfl

theorem map_seq (f : ∀ i, Mor (X.rep i) (Y.rep i))
    (g : ∀ i, Mor (Y.rep i) (Z.rep i)) :
    P.map X Z (fun i => f i ≫ₐ g i) = P.map X Y f ≫ₐ P.map Y Z g :=
  P.q.map_seq (P.raw X Y f) (P.raw Y Z g)

theorem map_add (f g : ∀ i, Mor (X.rep i) (Y.rep i)) :
    P.map X Y (fun i => f i + g i) = P.map X Y f + P.map X Y g :=
  P.q.map_add (P.raw X Y f) (P.raw X Y g)

theorem map_neg (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    P.map X Y (fun i => - f i) = - P.map X Y f :=
  P.q.map_neg (P.raw X Y f)

theorem map_sub (f g : ∀ i, Mor (X.rep i) (Y.rep i)) :
    P.map X Y (fun i => f i - g i) = P.map X Y f - P.map X Y g :=
  P.q.map_sub (P.raw X Y f) (P.raw X Y g)

def iso (e : ∀ i, IsoA (X.rep i) (Y.rep i)) : IsoA X Y where
  hom := P.map X Y fun i => (e i).hom
  inv := P.map Y X fun i => (e i).inv
  hom_inv := by rw [← map_seq]; simp
  inv_hom := by rw [← map_seq]; simp

theorem map_fst :
    P.map (bip X Y) X (fun i => bip.fst (Y := Y.rep i)) = bip.fst := rfl

theorem map_snd :
    P.map (bip X Y) Y (fun i => bip.snd (X := X.rep i)) = bip.snd := rfl

theorem map_inl :
    P.map X (bip X Y) (fun i => bip.inl (Y := Y.rep i)) = bip.inl := rfl

theorem map_inr :
    P.map Y (bip X Y) (fun i => bip.inr (X := X.rep i)) = bip.inr := rfl

theorem map_lift (f : ∀ i, Mor (X.rep i) (Y.rep i))
    (g : ∀ i, Mor (X.rep i) (Z.rep i)) :
    P.map X (bip Y Z) (fun i => bip.lift (f i) (g i)) =
      bip.lift (P.map X Y f) (P.map X Z g) := by
  unfold bip.lift
  rewrite [← P.map_inl Y Z, ← P.map_inr Y Z, ← map_seq, ← map_seq, ← map_add]
  rfl

theorem map_desc_bip (f : ∀ i, Mor (Y.rep i) (X.rep i))
    (g : ∀ i, Mor (Z.rep i) (X.rep i)) :
    P.map (bip Y Z) X (fun i => bip.desc (f i) (g i)) =
      bip.desc (P.map Y X f) (P.map Z X g) := by
  unfold bip.desc
  rewrite [← P.map_fst Y Z, ← P.map_snd Y Z, ← map_seq, ← map_seq, ← map_add]
  rfl

theorem map_bip_map (W : P.cat) (f : ∀ i, Mor (X.rep i) (Y.rep i))
    (g : ∀ i, Mor (Z.rep i) (W.rep i)) :
    P.map (bip X Z) (bip Y W) (fun i => bip.map (f i) (g i)) =
      bip.map (P.map X Y f) (P.map Z W g) := by
  unfold bip.map
  rewrite [← P.map_fst X Z, ← P.map_snd X Z, ← map_seq, ← map_seq, ← map_lift]
  rfl

variable {X Y}

/-- Every arrow is a right roof on raw arrows. -/
theorem roof (g : Mor X Y) :
    ∃ (W : P.cat) (s : ∀ i, Mor (W.rep i) (X.rep i))
      (f : ∀ i, Mor (W.rep i) (Y.rep i)),
      (P.map W X s).IsIso ∧ P.map W X s ≫ₐ g = P.map W Y f := by
  obtain ⟨W, s, f, ⟨h,k⟩, he⟩ :=
    P.quo.roof' (X := P.repr X) (Y := P.repr Y) g
  change (P.q.map s).Monic at h
  exact ⟨P.q W, fun i => (P.eval i).map s, fun i => (P.eval i).map f, h.isIso k, he⟩

/-- To test naturality, test on raw arrows. -/
theorem natural {D : Ac} (F G : AF P.cat D) (α : ∀ X, Mor (F X) (G X))
    (h : ∀ X Y f, F.map (P.map X Y f) ≫ₐ α Y = α X ≫ₐ G.map (P.map X Y f))
    (g : Mor X Y) : F.map g ≫ₐ α Y = α X ≫ₐ G.map g := by
  obtain ⟨W, s, f, hs, he⟩ := P.roof g
  apply (F.map_isIso hs).cancel_left.mp
  rw [← Mor.seq_assoc, ← AF.map_seq, he, h, ← he, AF.map_seq,
    ← Mor.seq_assoc, ← h, Mor.seq_assoc]

end OAI.NumberTheory.Langlands.ULPlan
