module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Bill

/-!
# Pairing a slab tile on nominal labels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply

variable {I σ : Type} {M : Machine I} {s : Station I} {p : Lamps M}
    {H : Type} [AddCommGroup H] {O : Orchard σ}
    {D ι : Type} [AddCommGroup D]

open Cube Wall Filter Orchard.Prices

namespace Bill.Valid

variable {R : Roster} {S : Wall.Shape R} {τ : Type}
    [Finite τ] {Q : Counter S τ} {v : Viewer M}
    {q : Annual s v.lamp O H} {r : Recipe q D}
    {h : Heading D ι} {c : Bill r Q}
    (b : c.Valid h) (g : r.Valid h)
include b

variable {n : ℕ}

omit b in
lemma isAway {i : Vtx (n+1)} (hk : 1 ≤ level (back i)) : Band.Away i := by
  intro ne
  change back i = ⊥ at ne
  have : level (back i) = 0 := by
    rw [ne]
    show level (fun _ : Fin n => false) = 0
    simp [level]
  omega

omit b in
private lemma vertex (k : ℕ) (hk : k ≤ n) : ∃ i : Vtx n, level i = k := by
  induction k generalizing n with
  | zero => exact ⟨fun _ => false, by simp [level]⟩
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨i,e⟩ := ih (Nat.le_of_succ_le_succ hk)
      exact ⟨face 0 true i, by
        rw [level_back, face_i, back_face,e]
        simp [add_comm]⟩

lemma label_slab (u a d w f) (i : Vtx (n+1)) :
    slabLabel Q (c.label (u,a)) d (c.label (w,f)) i =
      c.label (u + Band.steps i • w, Band.yaw (c.debit d) a f i) := by
  have t : (if i 0 then Orchard.Prices.relief Q d else 0) =
      c.label (0, if i 0 then -c.debit d else 0) := by
    split
    · exact (b.relief _).symm
    · exact (map_zero _).symm
  rw [slabLabel, slabLayer,t,← map_nsmul,← map_add,← map_add, Prod.mk_add_mk u, add_zero]
  rfl

omit b in
private lemma widen {x u} (h : s.variety x u) (w) (k : ℕ) :
    s.variety (x + k • w) (u + k • s.here w) := by
  unfold Station.variety
  rw [map_add,map_nsmul]
  refine ⟨fun _ => add_le_add (h.1 _) le_rfl, fun i => ?_⟩
  rw [Pi.add_apply,Pi.add_apply, add_right_comm _ _ (s.pad : ℝ)]
  exact add_le_add (h.2 _) le_rfl

lemma slab_pair {w f x u a d}
    (window : 0 < q.W) (amp : O.dim < n)
    (hot : c.Hot w f)
    (var : s.variety x u)
    (safe : c.Safe d x a)
    (cover : Band.Covers h.live n (c.debit d) x a w f) :
    (c.price.slab q.W n (c.label (u,a)) d (c.label (s.here w,f))).Pairable := by
  apply b.tiler.slab_pairable window amp (safe _ var) hot.1 hot.2
  intro side k hk hk'
  obtain ⟨i,rfl⟩ := vertex k hk'
  rw [← slabLabel_face,b.label_slab]
  exact b.fits (cover _ (isAway (by rw [back_face]; exact hk))) _ (widen var _ _)

include g

lemma aperture_slab (a d f) (i : Vtx (n+1)) :
    r.aperture (Band.yaw (c.debit d) a f i) =
      r.aperture a + level (back i) • r.aperture f := by
  rw [Band.yaw, map_add, map_nsmul, map_add]
  rw [show r.aperture (if i 0 then -c.debit d else 0) = 0 by
    split
    · rw [map_neg, (g.relief (b.eff d)).1, neg_zero]
    · exact map_zero _]
  rw [add_zero]
  rfl

end Bill.Valid

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
