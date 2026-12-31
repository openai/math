module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Scale

/-!
# Edge tolerance

Even after losing a paid badge and singling out a fastest
badge, each dust token retains a faster companion for its grains.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Supply Vacuum Dust Easel Filter

open Finset

namespace Piece
variable {S : Scheme} {d : Draft} {T : Tray} {R : ℝ} {A : Tokens} {z : Cell Badge} {x : Badge}
  (p : Piece S d T R A z x)

/-- Keep dust payments which remain after setting aside the fastest. -/
def mandatory (S : Scheme) (d : Draft) (A : Tokens) (z : Cell Badge) (x : Badge) : Badges :=
  S.base d (A.filter fun t => 0 < (S.brush (dials d) t).p.g) ∩ z.A.erase x

lemma width_nonneg (S : Scheme) (x : Badge) : 0 ≤ x.width S.col := by
  rw [Badge.width]
  split
  · exact x.pos.le
  · exact le_rfl

lemma width_mono (S : Scheme) : Monotone S.width :=
  fun _ _ s => sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => width_nonneg ..)

include p

lemma mandatory_bound : S.width (mandatory S d A z x) ≤ S.debit z.G := by
  unfold mandatory
  refine (width_mono S inter_subset_left).trans ?_
  rw [p.grains,Scheme.debit_eq,Scheme.width,Scheme.base_width,sum_filter]
  refine sum_le_sum ?_
  intro t k
  cases e : t.kind with
  | step | mark => simp [Scheme.brush,e,Pigment.debit]
  | dust =>
    rw [Scheme.brush]
    simp only [e,ite_eq_left (p.lit _ k),Scheme.literal_foot,Scheme.literal_debit]
    split <;> norm_num

lemma companion {t : Token} (k : t ∈ A) (g : 0 < (S.brush (dials d) t).p.g) :
    ∃ y ∈ (S.brush (dials d) t).paid, y ∈ mandatory S d A z x := by
  let b := S.brush (dials d) t
  have c : 2 < b.paid.card := by
    rw [Brush.paid,card_image_of_injective _ b.plus_inj,card_range]
    cases e : t.kind with
    | step | mark => simp [Scheme.brush,e] at g
    | dust =>
      simpa only [b,Scheme.brush,e,ite_eq_left (p.lit _ k),Scheme.literal_count] using
        (show 2 < 4 * (dials d).M by have := (dials d).M_pos; omega)
  let W := insert x (S.base d A \ z.A)
  have : W.card ≤ 2 := (card_insert_le _ _).trans (Nat.add_le_add_right p.lost 1)
  obtain ⟨y,n,a⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt this c)
  refine ⟨y,n,mem_inter.mpr ⟨mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨k,g⟩,n⟩,?_⟩⟩
  have m : y ∈ S.base d A := mem_biUnion.mpr ⟨_,k,n⟩
  refine mem_erase.mpr ⟨fun e => a (mem_insert.mpr (.inl e)), ?_⟩
  by_contra h
  exact a (mem_insert.mpr (.inr (mem_sdiff.mpr ⟨m,h⟩)))

lemma outruns {X Y : Badges} (s : mandatory S d A z x ⊆ X) (k : Y ∈ z.G) :
    (T.shelf S.face).Lags Y X := by
  rw [p.grains] at k
  obtain ⟨t,a,m⟩ := mem_biUnion.mp k
  obtain ⟨_,i,rfl⟩ := mem_image.mp m
  obtain ⟨y,n,r⟩ := p.companion a ((Nat.zero_le _).trans_lt (mem_range.mp i))
  intro _ h
  obtain ⟨_,_,rfl⟩ := mem_image.mp h
  obtain ⟨_,_,rfl⟩ := mem_image.mp n
  refine ⟨_,s r,rfl,Or.inr ⟨rfl,Request.exp_lt.mpr ?_⟩⟩
  simp [Brush.plus,Brush.minus,Request.priority,Prod.Lex.lt_iff]

end Piece
end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
