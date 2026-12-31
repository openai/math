module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Stack

/-!
# Strip-NAND inequalities
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

section
variable {L M N : Type} [Lattice L] [Ranked L] [BoundedOrder L]
  [Lattice M] [Ranked M] [BoundedOrder M] [Lattice N] [Ranked N] [BoundedOrder N]
  (T : IndepPair L M N)

omit [Ranked N] [BoundedOrder N] in
lemma distrib_spin [IsModularLattice N] {a b c : N}
    (h : (a ⊔ b) ⊓ c = a ⊓ c ⊔ b ⊓ c) :
    a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c := by
  calc
    _ = a ⊓ ((a ⊔ b) ⊓ (b ⊔ c)) := by rw [← inf_assoc, inf_sup_self]
    _ = a ⊓ (b ⊔ a ⊓ c) := by
      rw [inf_comm (a ⊔ b), sup_inf_assoc_of_le _ le_sup_right,inf_comm c,h,
        sup_comm (a ⊓ c), ← sup_assoc, sup_inf_self]
    _ = _ := (inf_sup_assoc_of_le _ inf_le_left).symm

lemma strip_left (x u : L) (v : M) :
    T.left x ⊓ (T.left u ⊔ T.right v) = T.left (x ⊓ u) ⊔ T.rect x v := by
  rw [map_inf]
  exact distrib_spin (by rw [← map_sup]; exact T.sup_rect ..)

lemma strip_two (x u : L) (y v : M) :
    T.rect x y ⊓ (T.left u ⊔ T.right v) ≤ T.left (x ⊓ u) ⊔ T.right (y ⊓ v) := by
  rw [IndepPair.rect,inf_comm (T.left x),inf_assoc,strip_left]
  refine (inf_le_inf_left _ (sup_le_sup_left (show T.rect x v ≤ _ from inf_le_right) _)).trans ?_
  rw [sup_comm]
  change T.swap.left y ⊓ (T.swap.left v ⊔ T.swap.right _) ≤ _
  rw [strip_left]
  exact sup_le le_sup_right (le_sup_of_le_left inf_le_right)
end

variable {t : Terrain} {d e e' j : Desk t} {I J : Type}

variable (u : I → d.Push e) (v : J → d.Push e') (f : e.Push j) (g : e'.Push j)

def box (x : I → d.F.Single) : e.F.Single := ⨅ i, (u i).f (x i)
def bars (x : I → d.F.Single) : e.F.Single := ⨆ i, (u i).f (x i)

lemma box_le (x i) : box u x ≤ (u i).f (x i) := iInf_le _ _

lemma box_mono {x y} (h : x ≤ y) : box u x ≤ box u y :=
  iInf_mono fun i => (u i).f.mono (h i)

lemma box_one (f : d.Push e) (x) : box (fun _ : Unit => f) x = f.f (x ()) := by
  simp [box]

lemma box_push (x) : f.f (box u x) = box (fun i => f.comp (u i)) x :=
  f.fone.map_iInf _

lemma box_forks (x) :
    box (forks u v f g) x =
      f.f (box u (x ∘ Sum.inl)) ⊓ g.f (box v (x ∘ Sum.inr)) := by
  rw [box_push,box_push,box,iInf_sum]; rfl

lemma box_equiv (a : J ≃ I) (x) :
    box (fun j => u (a j)) x = box u (x ∘ a.symm) := by
  rw [box, ← a.symm.iInf_comp]
  simp [box]

lemma bars_one (f : d.Push e) (x) : bars (fun _ : Unit => f) x = f.f (x ()) := by
  simp [bars]

lemma bars_push (x) : f.f (bars u x) = bars (fun i => f.comp (u i)) x :=
  f.fone.map_iSup _

lemma bars_forks (x) :
    bars (forks u v f g) x =
      f.f (bars u (x ∘ Sum.inl)) ⊔ g.f (bars v (x ∘ Sum.inr)) := by
  rw [bars_push,bars_push,bars,iSup_sum]; rfl

lemma bars_equiv (a : J ≃ I) (x) :
    bars (fun j => u (a j)) x = bars u (x ∘ a.symm) := by
  rw [bars, ← a.symm.iSup_comp]
  simp [bars]

lemma box_inf (x y) : box u x ⊓ box u y = box u (fun i => x i ⊓ y i) := by
  unfold box
  rw [← iInf_inf_eq]
  exact iInf_congr fun i => ((u i).f.app_inf ..).symm

lemma box_flat {x} (h : ∀ i, d.Horiz (x i)) : e.Horiz (box u x) := by
  choose y hy using fun i => (u i).horiz (h i)
  refine ⟨_,((e.hf.hom _).map_iInf y).trans (iInf_congr hy)⟩

namespace Stack
variable {u}

lemma strip (h : Stack u) (x y) :
    box u x ⊓ bars u y ≤ bars u (fun i => x i ⊓ y i) := by
  induction h with
  | one f => rw [box_one,bars_one,bars_one,f.f.app_inf]
  | @fork _ _ _ _ _ _ _ f g _ _ F _ ih ih' =>
    rw [box_forks,bars_forks,bars_forks]
    exact (strip_two F.music ..).trans
      (sup_le_sup (f.f.mono (ih _ _)) (g.f.mono (ih' _ _)))
  | relabel _ a ih =>
    rw [box_equiv,bars_equiv,bars_equiv]
    exact ih _ _

lemma rk_box (h : Stack u) (x) :
    rk (box u (fun _ => x)) = rk x ^ Nat.card I := by
  induction h with
  | one => simp [box_one]
  | fork hu hv F _ ih ih' =>
    have := hu.finite
    have := hv.finite
    rw [box_forks,F.left.indep,Nat.card_sum,pow_add,← ih,← ih']
    rfl
  | relabel _ a ih => rw [box_equiv,Nat.card_congr a]; exact ih

end Stack

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
