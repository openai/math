module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Pages

/-!
# Token taxes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


def base (T : Tray) (t : Token) := t.base (issue T t).draft
def dust (T : Tray) (t : Token) := t.grains (issue T t).draft

def tax (p : Ticket) (s : ℕ) := ray (page p s) (1+bonus p s)

variable {T : Tray} {F : Face} {s : ℕ} {p : Ticket} {A B : Tokens} {t : Token}

lemma tax_le (p s x) : tax p s x ≤ 2 := ray_le (by linarith [bonus_le p s]) (by norm_num) x

lemma base_width (T : Tray) (A : Tokens) (x) :
    width (T.base A) x = ∑ t ∈ A, width (base T t) x := by
  simp only [width,Badges.width,Tray.base,base,issue,Rat.cast_sum]
  rw [sum_biUnion]
  intro _ _ _ _ n
  refine disjoint_left.mpr fun _ h g => ?_
  obtain ⟨_,_,e⟩ := Token.base_core h
  obtain ⟨_,_,d⟩ := Token.base_core g
  cases Request.badge_injective (e.symm.trans d)
  exact n rfl

lemma base_mem (h : t ∈ A) : base T t ⊆ T.base A := fun _ g => mem_biUnion.mpr ⟨_,h,g⟩

lemma dust_shared {Y Z : Badges} {u} (y : Y ∈ dust T t) (z : Z ∈ dust T u)
    {b} (by' : b ∈ Y) (bz : b ∈ Z) : t = u ∧ Y = Z := by
  obtain ⟨_,_,e,_,rfl⟩ := Token.grains_eq y
  obtain ⟨_,_,e',_,rfl⟩ := Token.grains_eq z

  obtain ⟨_,_,f⟩ := mem_image.mp by'
  obtain ⟨_,_,g⟩ := mem_image.mp bz
  obtain ⟨rfl,_,rfl,_⟩ := Request.core.inj (Request.badge_injective (f.trans g.symm))
  cases e.symm.trans e'
  exact ⟨rfl,rfl⟩

lemma dust_pairs {Y Z} (y : Y ∈ T.dust A) (z : Z ∈ T.dust B) (n : Y ≠ Z) :
    Disjoint Y Z := by
  obtain ⟨_,_,y⟩ := mem_biUnion.mp y
  obtain ⟨_,_,z⟩ := mem_biUnion.mp z
  exact disjoint_left.mpr fun _ a b => n (dust_shared y z a b).2

lemma dust_pick {Y} (y : Y ∈ T.dust A) : ∃ t ∈ snow A, Y ∈ dust T t := by
  obtain ⟨t,h,y⟩ := mem_biUnion.mp y
  obtain ⟨_,_,e,_⟩ := Token.grains_eq y
  exact ⟨_,mem_snow.mpr ⟨h,fun d => d _ e⟩,y⟩

structure Bill (T : Tray) (s : ℕ) (A : Tokens) : Prop extends Blank A where
  valid : A ⊆ T.kit.tokens
  slot : ∀ t ∈ A, t.slot = s

namespace Bill

lemma union (a : Bill T s A) (b : Bill T s B) (d : Disjoint A B) :
    Bill T s (A ∪ B) :=
  ⟨a.toBlank.union b.toBlank d,union_subset a.valid b.valid,
    forall_mem_union.mpr ⟨a.slot,b.slot⟩⟩

lemma sub (a : Bill T s A) (k : B ⊆ A) (b : Blank B) : Bill T s B :=
  ⟨b,k.trans a.valid,fun _ m => a.slot _ (k m)⟩

variable (a : Bill T s A) (c : Calendar T F)
include a c

lemma issue_mem (h : t ∈ snow A) : issue T t ∈ T :=
  Vacuum.issue_mem c.names (a.valid (snow_sub _ h))

lemma kind (h : t ∈ snow A) : t.kind = .dust (page (issue T t) s) := by
  obtain ⟨_,e⟩ := snow_dust h
  have r := (c.names.listed (a.valid (snow_sub _ h))).2
  rw [e,(r.dust e).1, a.slot _ (snow_sub _ h)]
  rfl

lemma surplus (h : t ∈ snow A) :
    width (base T t) = ray (page (issue T t) s) (bonus (issue T t) s) := by
  funext x
  rw [base,Token.base,a.kind c h]
  apply width_image _ _ (fun _ => rfl)
  exact fun _ => ite_eq_left (Rat.cast_pos (K := ℝ) |>.mp (bonus_pos ..))

lemma bite_width (h : t ∈ snow A) {Y} (y : Y ∈ dust T t) :
    width Y = ray (page (issue T t) s) (bite (issue T t) s) := by
  obtain ⟨_,_,e,_,rfl⟩ := Token.grains_eq y
  cases TokenKind.dust.inj (e.symm.trans (a.kind c h))
  funext x
  apply width_image _ _ (fun _ => rfl)
  exact fun _ => ite_eq_left (Rat.cast_pos (K := ℝ) |>.mp (bite_pos ..))

lemma size (h : t ∈ snow A) : (dust T t).card = batch (issue T t) s := by
  have e := a.kind c h
  have m := (c.names.listed (a.valid (snow_sub _ h))).2.dust_nonempty e
  simp only [dust,Token.grains,e]
  rw [card_image_of_injective,card_range]; rfl
  intro i j f
  obtain ⟨x,hx⟩ := m
  obtain ⟨_,_,g⟩ := mem_image.mp (mem_of_subset (subset_of_eq f) (mem_image_of_mem _ hx))
  exact (Request.core.inj (Request.badge_injective g)).2.2.1.symm

lemma base_tax (x) : width (T.base A) x = ∑ t ∈ snow A, tax (issue T t) s x := by
  classical
  have n : (∑ t ∈ A, (t.width x : ℝ)) = 0 := by
    rw [← Rat.cast_sum,← Tokens.width, a.nil]; simp
  rw [base_width,← zero_add (∑ t ∈ snow A, tax (issue T t) s x),
      ← n,snow,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro t h
  split
  · rename_i k
    have g := mem_snow.mpr ⟨h,k⟩
    rw [Token.width_of_dust (a.kind c g),a.slot _ h,a.surplus c g,tax]
    by_cases u : x ∈ page (issue T t) s
    · simp [ray,u,(page_col u).2]
    · simp [ray,u]
  · rename_i k
    have d : t.Dry := not_not.mp k
    rcases d.width_cases with e|⟨_,_,_,e⟩
    · simp [base,d.base,width,Badges.width,e]
    · exact (a.unmarked _ h _ _ e).elim

lemma dust_batch : (T.dust A).card = ∑ t ∈ snow A, batch (issue T t) s := by
  have e : T.dust A = (snow A).biUnion (dust T) :=
    Subset.antisymm (fun _ y => mem_biUnion.mpr (dust_pick y))
      (T.dust_mono (snow_sub _))
  rw [e,card_biUnion]
  · exact sum_congr rfl fun _ h => a.size c h
  · intro _ h _ _ n
    refine disjoint_left.mpr fun _ y z => ?_
    obtain ⟨_,m⟩ := Token.grain_nonempty (c.names.listed (a.valid (snow_sub _ h))).2 y
    exact n (dust_shared y z m m).1

end Bill

lemma dust_lags {Y} (y : Y ∈ T.dust A) : (T.shelf F).Lags Y (T.base A) := by
  obtain ⟨t,h,g⟩ := dust_pick y
  obtain ⟨_,_,e,_,rfl⟩ := Token.grains_eq g
  intro _ m
  obtain ⟨x,k,rfl⟩ := mem_image.mp m
  have sub := base_mem (T:=T) (snow_sub _ h)
  simp only [base,Token.base,e] at sub
  refine ⟨_,sub (mem_image_of_mem _ k),rfl,.inr ⟨rfl,Request.exp_lt.mpr ?_⟩⟩
  simp [Request.priority,Prod.Lex.lt_iff]



end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
