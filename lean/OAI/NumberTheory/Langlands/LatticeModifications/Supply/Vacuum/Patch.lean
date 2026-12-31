module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Balloon

/-!
# Auxiliary completions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


def tower (Z : Badges) := 1 + ∑ b ∈ Z, b.q

def diff (Z : Badges) (x : Col) := tower Z - Z.width x

variable {T : Tray} {F : Face} {s : ℕ} {p q : Ticket} {t : Token} {R : ℝ} {X A B : Tokens}
variable {Y Z : Badges} {L : Face} {i j : ℕ}

lemma tower_pos (Z) : 0 < tower Z :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun b _ => b.pos.le)

lemma diff_eq (Z x) : diff Z x = tower (Z.filter fun b => b.col ≠ x) := by
  rw [diff,tower,tower,Badges.width,add_sub_assoc,←sum_sub_distrib,sum_filter]
  congr 1
  exact sum_congr rfl fun b _ => by by_cases e : b.col = x <;> simp [Badge.width,e]

lemma diff_pos (Z x) : 0 < diff Z x := by rw [diff_eq]; exact tower_pos _

lemma tower_width (h : Z.face ⊆ L) : (tower Z : ℝ) = 1 + ∑ x ∈ L, width Z x := by
  simp only [tower,width,Badges.width,Rat.cast_sum,Rat.cast_add,Rat.cast_one]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun _ m => by rw [←Rat.cast_sum]; simp [Badge.width,h (mem_image_of_mem _ m)]

/-- Auxiliary increment to complete to L ray, height tower Z. -/
def patch (L : Face) (q : Ticket) (Z : Badges) (i : ℕ) : Badges :=
  L.image fun x => (Request.aux q.name x (diff Z x) i).badge

lemma patch_face : (patch L q Z i).face = L := by
  rw [Badges.face,patch,image_image]
  exact image_id

lemma patch_width (h : Z.face ⊆ L) : width Z + width (patch L q Z i) = ray L (tower Z) := by
  funext x
  rw [Pi.add_apply,patch,width_image _ (diff Z) (fun _ => rfl)
    (fun _ => ite_eq_left (diff_pos ..)),ray]
  split
  · rw [diff,Rat.cast_sub,width]; abel
  · rename_i n
    rw [width_zero (X := Z) (fun m => n (h m)),add_zero]

lemma patch_pairs (n : i ≠ j) : Disjoint (patch L q Z i) (patch L q Z j) := by
  apply disjoint_left.mpr
  intro _ a b
  obtain ⟨_,_,e⟩ := mem_image.mp a
  obtain ⟨_,_,f⟩ := mem_image.mp b
  exact n (Request.aux.inj (Request.badge_injective (e.trans f.symm))).2.2.2

lemma patch_disjoint : Disjoint (T.base A) (patch L q Z i) := by
  apply disjoint_left.mpr
  intro _ a b
  obtain ⟨_,_,a⟩ := mem_biUnion.mp a
  obtain ⟨_,_,e⟩ := Token.base_core a
  obtain ⟨_,_,f⟩ := mem_image.mp b
  cases Request.badge_injective (f.trans e)

lemma patch_grain (y : Y ∈ T.dust A) : Disjoint (patch L q Z i) Y := by
  apply disjoint_left.mpr
  intro _ b a
  obtain ⟨_,_,y⟩ := mem_biUnion.mp y
  obtain ⟨_,_,_,e⟩ := Token.grain_core y a
  obtain ⟨_,_,f⟩ := mem_image.mp b
  cases Request.badge_injective (f.trans e)

lemma patch_sub (m : q ∈ T) (e : L ⊆ q.shape) (z : Z ⊆ q.draft.palette)
    (n : i < q.draft.n) : patch L q Z i ⊆ T.badges := by
  intro _ b
  obtain ⟨x,xL,rfl⟩ := mem_image.mp b
  apply mem_biUnion.mpr
  have w : diff Z x ∈ q.draft.auxWidths := by
    rw [diff_eq]
    exact mem_image.mpr ⟨_,mem_powerset.mpr ((filter_subset _ _).trans z),rfl⟩
  exact ⟨_,m,mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨_,e xL,
    mem_biUnion.mpr ⟨_,w,mem_image_of_mem _ (mem_range.mpr n)⟩⟩))⟩

lemma patch_lag (c : T.Names) (m : q ∈ T) (g : q.zoom ≤ T.zoom t.addr.lane)
    {b} (a : b ∈ patch L q Z i) : T.lags b t.pay := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp a
  have r : T.zoom q.name ≤ T.zoom t.addr.lane := by
    rw [Tray.zoom,c.lookup m]
    exact g
  rcases r.eq_or_lt with e|k
  · exact Or.inr ⟨e,Request.exp_lt.mpr (Prod.Lex.lt_iff.mpr (Or.inl (Nat.succ_pos _)))⟩
  · exact Or.inl k

namespace Rise
variable (k : Rise T F s p t R X A B) (c : Calendar T F)
include k c

lemma tower_le : (tower (T.base (X ∪ A)) : ℝ) ≤ (sheet p s).height R := by
  rw [tower_width (k.face c),Pad.height]
  apply add_le_add le_rfl
  apply le_trans (sum_le_sum fun _ _ => k.width c _)
  rw [sum_const,nsmul_eq_mul]
  exact le_rfl

lemma patch_lane : ∃ q ∈ T, page p s ⊆ q.shape ∧ T.base (X ∪ A) ⊆ q.draft.palette ∧
    q.zoom ≤ T.zoom t.addr.lane := by
  let U := T.filter fun q => q.zoom ≤ T.zoom t.addr.lane
  have m : p ∈ U := by
    obtain ⟨_,h,rfl⟩ := k.peel.has
    refine mem_filter.mpr ⟨k.ticket c,?_⟩
    rcases Tray.score_lt.mp (k.pay.lag _ (snow_sub _ h)) with g|⟨g,_⟩ <;> exact g.le
  obtain ⟨q,qU,max⟩ := Set.Finite.exists_maximalFor id _ U.finite_toSet ⟨_,m⟩
  obtain ⟨qT,r⟩ := mem_filter.mp qU
  have high {z} (h : z ∈ U) : z ≤ q :=
    (c.chain (mem_filter.mp h).1 qT).elim id (max h)
  refine ⟨_,qT,fun _ x => (high m).2.2 (page_col x).1,?_,r⟩

  intro b bZ
  obtain ⟨u,h,d⟩ := mem_biUnion.mp bZ
  obtain ⟨j,r⟩ := c.names.listed (k.sub h)
  have e : b.lane = u.addr.lane := by obtain ⟨_,_,rfl⟩ := Token.base_core d; rfl
  have w : T.zoom u.addr.lane ≤ T.zoom t.pay.lane := by
    rw [←e]
    rcases eq_or_ne b t.pay with rfl|n; exact le_rfl
    rcases (k.hit c).fast _ bZ n with g|⟨g,_⟩ <;> exact g.le
  exact c.palette j qT (high (mem_filter.mpr ⟨j,w⟩)).1 _ r.mem (mem_union_left _ d)

end Rise

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
