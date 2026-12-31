module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Royal
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Jet

/-!
# A dress with literal price chips and literal total pigment
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point


open Supply Finset Filter

variable {I : Type} {U : UFrame I} {x : Badge → Chip} {k : I → MicroLens}
  {A : Badges} {a : Badge}


open Jet

structure Dress.Ribbon (D : Dress) (U : UFrame I) (x : Badge → Chip)
    (k : I → MicroLens) (A : Badges) : Prop where
  sub : A ⊆ D.keep
  anchor : D.a ∈ A
  fresh : D.wide ∉ A
  jet : Jet U x k D.a D.hull
  polished : ∀ b ∈ D.hull, b ∉ A → Polished x b
  wide : x D.wide = D.wide.chip
  price : ∀ b ∈ D.price, x b = b.chip
  fund_eq : ∀ c ∈ D.f, fund x D.keep c = diag (D.n * D.W)

namespace Jet

variable {f : Face} {W : ℚ} {n : ℕ}

private lemma keep (j : Jet U x k a A) (M : Mint x) (sub : A.face ⊆ f)
    (q : ℚ) (room : ∀ c ∈ f, gold (diag q - fund x A c)) :
    ∃ B, A ⊆ B ∧ Jet U x k a B ∧ (∀ b ∈ B, b ∉ A → Polished x b) ∧
      B.face = f ∧ ∀ c ∈ f, fund x B c = diag q := by
  obtain ⟨B,b,d,j'⟩ := j.stack M (g := fun c => diag q - fund x A c)
    (fun c hc => ⟨M.G.sub_mem (M.diag_mem _) (M.fund_mem _ _),room c hc⟩)
  refine ⟨_,subset_union_left,j',?_,?_,?_⟩
  · exact fun t ht n => b.polished t ((mem_union.mp ht).resolve_left n)
  · change image _ _ = _
    rw [image_union]
    change A.face ∪ B.face = _
    rw [b.armory.face, union_eq_right.mpr sub]
  · intro c hc
    calc
      _ = fund x A c + fund x B c := sum_union d
      _ = _ := by rw [b.fund_eq hc,add_sub_cancel]

private lemma large (p : Coin) :
    ∀ᶠ W in atTop, gold (diag W - p) := by
  obtain ⟨q,h⟩ := exists_rat_gt p.2
  filter_upwards [eventually_gt_atTop p.1,eventually_ge_atTop q]
    with W fst snd
  exact ⟨sub_pos.mpr fst,sub_pos.mpr (h.trans_le (Rat.cast_le.mpr snd))⟩

private lemma roomy (q : Coin) (hq : gold (diag W - q))
    (r : Coin) (hr : r ≤ diag W) (p : 0 < W) (hn : 2 ≤ n) :
    gold (diag (n*W) - (r + q)) := by
  have d : diag W + diag W ≤ diag (n*W) := by
    rw [← map_add]
    have l : W+W ≤ n*W :=
      (two_mul _).symm.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) p.le)
    exact ⟨l,Rat.cast_le.mpr l⟩
  exact ⟨sub_pos.mpr ((add_lt_add_of_le_of_lt hr.1 (sub_pos.mp hq.1)).trans_le d.1),
    sub_pos.mpr ((add_lt_add_of_le_of_lt hr.2 (sub_pos.mp hq.2)).trans_le d.2)⟩

theorem ready (j : Jet U x k a A) (M : Mint x) (sub : A.face ⊆ f) :
    ∀ᶠ W : ℚ in atTop, ∀ n, 2 ≤ n →
      ∃ D : Dress, D.Ribbon U x k A ∧ D.f = f ∧ D.a = a ∧ D.W = W ∧ D.n = n := by
  filter_upwards [eventually_gt_atTop 0,
    eventually_all.mpr (fun c : f => large (fund x A c))]
    with W pos room n hn
  have g := gold_diag pos
  obtain ⟨b,fresh,j₁,e,v,s⟩ := j.grow M a.col (M.diag_mem W) g
  have face : (insert b A).face ⊆ f := by
    rw [Badges.face,image_insert,e]
    exact insert_subset (sub (mem_image_of_mem _ j.fast.1)) sub
  have ok c (hc : c ∈ f) :
      gold (diag (n*W) - fund x (insert b A) c) := by
    rw [fund,sum_insert fresh]
    refine roomy _ (room ⟨c,hc⟩) _ ?_ pos hn
    split
    · exact v.le
    · exact ⟨g.1.le,g.2.le⟩
  obtain ⟨B,keep,j₂,pol,faceB,h⟩ := keep j₁ M face _ ok
  obtain ⟨P,price,d,j₃⟩ := j₂.stack M (g := fun _ => diag W) (f := f)
    (fun _ _ => ⟨M.diag_mem _,g⟩)
  have width c (hc : c ∈ f) : B.width c = n*W :=
    (fund_fst x B c).symm.trans (congrArg Prod.fst (h c hc))
  have subB := (subset_insert ..).trans keep
  let L : Livery := ⟨B,P,f,W,n,pos,price.armory,faceB,width,d⟩
  let D : Dress := ⟨L,a,b,subB j.fast.1,keep (mem_insert_self ..),congrArg Prod.fst v⟩
  refine ⟨D,⟨subB,j.fast.1,fresh,j₃,?_,s.literal v,?_,h⟩,rfl,rfl,rfl,rfl⟩
  · intro t ht n
    rcases mem_union.mp ht with k|k
    · by_cases e : t = b
      · exact e.symm ▸ s
      · exact pol t k (by simp [e,n])
    · exact price.polished t k
  · exact fun b hb => (price.polished b hb).literal (price.value_eq b hb)

end Jet

end OAI.NumberTheory.Langlands.LatticeModifications.Point
