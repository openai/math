module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.JointsActor
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Flutter

/-!
# Transport of actor incidences through exchange and maps
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile

open Exchange Step Actors

variable {n : ℕ} {E : Type} {P : Profile n E} {t : P.Tip}
  {A B : Type} [CommRing A] [CommRing B]

namespace Tip

private lemma flap {d d' : Square n E A} {x y : Step n E}
    {f : A →+* B} {γ α : A} (ok : Flutter f γ α)
    {γ' α' : B} (l : f γ = γ') (r : f α = α')
    (hd : d.Valid x y γ α) (hd' : d'.Valid x y γ α)
    {U : x.Edge γ} {V : y.Edge α} (g : U.dst * d.g = d'.g * V.src) :
    ∃ L R, (d.map f).Coheres (d'.map f) (Edge.map f l U) (Edge.map f r V) L R := by
  subst γ' α'
  exact ok hd hd' g

variable {tag : P.Panel → A} {tag' : t.dst.Panel → A}
  {u : P.Actors tag} {v : t.dst.Actors tag'}
  {x x' : P.VertexData A} {y y' : t.dst.VertexData A}
  {toTag : P.Panel → B} {toTag' : t.dst.Panel → B}
  (f : A →+* B) (ht : ∀ i, f (tag i) = toTag i)
  (ht' : ∀ i, f (tag' i) = toTag' i)
  (m : ∀ i, tag i = tag' (t.panel i))
  (e : ∀ i, toTag i = toTag' (t.panel i))
  {a : TipData n E} (h : t.info = some a)

lemma leftEdge_map :
    leftEdge h (map f ht u) = Edge.map f (ht _) (leftEdge h u) := rfl

lemma rightEdge_map :
    rightEdge h (map f ht u) = Edge.map f (ht _) (rightEdge h u) := rfl

lemma newLeft_map :
    newLeft h e (map f ht' v) = Edge.map f (ht _) (newLeft h m v) := rfl

lemma newRight_map :
    newRight h e (map f ht' v) = Edge.map f (ht _) (newRight h m v) := rfl

variable (F : Gauge n E A →* Gauge n E A)

include e in
lemma exists_rivets_map
    (flutter : ∀ a (h : t.info = some a),
      Flutter f (tag (.inl (t.fst h))) (tag (.inl (t.snd h))))
    (F' : Gauge n E B →* Gauge n E B)
    (hF : ∀ g, Gauge.map f (F g) = F' (Gauge.map f g))
    (j : t.Joins tag x y) (j' : t.Joins tag x' y') (hu : act F u x = x') :
    ∃ w : t.dst.Actors toTag',
      t.Rivets (map f ht u) w ∧ act F' w (VertexData.map f y) = VertexData.map f y' := by
  refine exists_rivets_of F' e (j.map f ht) (j'.map f ht) ?_ ?_
  · rw [← map_act F f ht F' hF,hu]
  intro a h
  rw [square_map,square_map,leftEdge_map,rightEdge_map]
  exact flap (flutter a h) _ _ (j.valid h) (j'.valid h) (governs F h hu y y')

include m in
lemma unique_rivets_map
    (hush : ∀ a (h : t.info = some a), Hush f (tag (.inl (t.snd h))))
    (hu : act F u x = x') {w : t.dst.Actors tag'}
    (hv : t.Rivets u v) (hw : t.Rivets u w)
    (gv : act F v y = y') (gw : act F w y = y') :
    map f ht' v = map f ht' w := by
  let toTag := fun i => f (tag i)
  have ht : ∀ i, f (tag i) = toTag i := fun _ => rfl
  have e : ∀ i, toTag i = toTag' (t.panel i) := fun i => (congrArg f (m i)).trans (ht' _)
  apply (hv.map f ht ht').rigid e (hw.map f ht ht')
  intro a h
  simp only [newLeft_map f ht ht' m e h,newRight_map f ht ht' m e h]
  exact (hush a h).unique (hv.coheres F h m hu gv) (hw.coheres F h m hu gw)

include m in
lemma lift_rivets
    {z : t.dst.Actors toTag'} (hz : t.Rivets (map f ht u) z)
    (surj : Function.Surjective (map f ht')) :
    ∃ w, t.Rivets u w ∧ map f ht' w = z := by
  have e : ∀ i, toTag i = toTag' (t.panel i) := by
    intro i; rw [← ht, m, ht']
  cases h : t.info with
  | none =>
    obtain ⟨v,hv⟩ := raw_rivets m u
    exact ⟨v, hv, (hv.map f ht ht').rigid e hz (by simp [h])⟩
  | some a =>
    obtain ⟨v,rfl⟩ := surj z
    obtain ⟨w,hw,hl,hr⟩ := patch_rivets h m u (newLeft h m v) (newRight h m v)
    refine ⟨w,hw,(hw.map f ht ht').rigid e hz ?_⟩
    intro b k
    obtain rfl : a = b := Option.some.inj (h.symm.trans k)
    simp only [newLeft_map f ht ht' m e h,newRight_map f ht ht' m e h,hl,hr,
      and_self]

open Gauge (matrix) in
private lemma preserves {d d' : Square n E A} {x y : Step n E} {γ α : A}
    {U : x.Edge γ} {V L : y.Edge α} {R : x.Edge γ}
    (hd : d.Valid x y γ α) (co : d.Coheres d' U V L R) :
    d'.Valid x y γ α := by
  rw [Square.valid_iff] at hd ⊢
  suffices d'.K x γ * y.shrink α * matrix V.dst =
      y.shrink α * d'.T x γ * matrix V.dst by

    replace this := congrArg (· * matrix V.dst⁻¹) this
    rwa [mul_assoc, Gauge.matrix_mul_matrix_inv, mul_one,
        mul_assoc (_ * d'.T x γ), Gauge.matrix_mul_matrix_inv, mul_one] at this
  rw [mul_assoc, V.across.1, ← mul_assoc, ← co.K, mul_assoc, hd,
    ← mul_assoc, ← L.across.1, mul_assoc, co.T, mul_assoc]

include m in
lemma Joins.act (j : t.Joins tag x y) (r : t.Rivets u v) :
    t.Joins tag (Actors.act F u x) (Actors.act F v y) := by
  obtain ⟨cx,ax⟩ := (act_iff_beam (u := u) (x := x) F).mp rfl
  obtain ⟨cy,ay⟩ := (act_iff_beam (u := v) (x := y) F).mp rfl
  constructor
  · intro k c
    apply mul_right_cancel (b := u.onset k)
    rw [← cx, j.cold k c, r.left_eq F (fun a h => (c a h).2), cy, r.onset_eq c.cool]
  · intro i
    have e := j.aux i
    rw [ax, ay] at e
    have g : (u.edge (.inr i)).src = (v.edge (.inr i)).src := congrArg Prod.fst (r.aux i)
    rw [g] at e
    exact mul_right_cancel e
  · intro a h
    exact preserves (j.valid h) (r.coheres F h m rfl rfl)

lemma Rivets.inv (r : t.Rivets u v) : t.Rivets u⁻¹ v⁻¹ :=
  ⟨fun i c => congrArg Inv.inv (r.cool i c),fun i => congrArg Inv.inv (r.aux i),
    congrArg Inv.inv r.close⟩

end Tip

end OAI.NumberTheory.Langlands.LatticeModifications.Profile
