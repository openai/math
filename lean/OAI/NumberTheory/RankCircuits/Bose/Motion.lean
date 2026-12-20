module

public import OAI.NumberTheory.RankCircuits.Bose.Basic
public import OAI.NumberTheory.RankCircuits.PriceGeometry.Interface
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Split

/-! # Convexity of sector prices and of the scalar model -/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor WireGeometry OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

variable {S K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} {P : Price W v}
  {S' : Type} {W' : Finset S' → ℝ} {Q : Price W' v}

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

variable {X I : Type}

lemma Extends.sector {f : S → S'} (h : Q.Extends f P)
    {L : Layout S X} (hL : L.supp.Finite) {w : X → ℝ} (hw : L.IsScore w) (T : X → K) :
    Q.sector (L.map f) w T = P.sector L w T := by
  have := Q.sector_scale P hL f id hw T zero_lt_one
    (fun M _ D => by rw [one_mul,Layout.map_id]; exact congrArg (WithBot.unbotD 0) (h M D))
  simpa using this

lemma sector_between (P : Price W v)
    {L : Layout I X} (hL : L.supp.Finite) {w a b : X → ℝ}
    (ha : L.IsScore a) (hb : L.IsScore b) {T : X → K}
    {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (f g h : I → S) (hm : ∀ i, Between P.d (f i) (g i) (h i) t)
    (hw : ∀ x, T x ≠ 0 → w x ≤ (1-t)*a x + t*b x) :
    P.sector (L.map h) w T ≤
      (↑(1-t):EReal)*P.sector (L.map f) a T + t*P.sector (L.map g) b T := by

  exact P.sector_interp P P hL h f g ha hb (sub_nonneg.mpr ht.2) ht.1
    (fun M _ D => P.real_between M D f g h ht (fun i _ => hm i)) hw

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price

namespace OAI.NumberTheory.RankCircuits.Bose
open Chip

lemma modelLayout_map {I : Type} (r : S) (p : I → S) (f : S → S') :
    (modelLayout r p).map f = modelLayout (f r) (fun i => f (p i)) := by
  simp [modelLayout,Layout.map_prod,Layout.map_pi,Layout.map_atom]

def modelScore {I : Type} [Fintype I] (b : ℝ) (a : I → ℝ)
    (x : (I → ℕ) × ℕ) :=
  ∑ i, a i * x.1 i - b * x.2

lemma model_isScore {I : Type} [Fintype I] (r : S) (p : I → S)
    (b : ℝ) (a : I → ℝ) :
    (modelLayout r p).IsScore (modelScore b a) :=
  Layout.IsScore.prod
    (.pi (w:=fun i (d:ℕ) => a i * d) (fun i => Layout.isScore_atom (p i) _))
    (Layout.isScore_atom r (fun d : ℕ => -(b*d)))

lemma model_finite_supp {I : Type} [Finite I] (r : S) (p : I → S) :
    (modelLayout r p).supp.Finite := by
  let f : Option I → S := fun i => i.elim r p
  change (modelLayout (f none) (fun i => f (some i))).supp.Finite
  rw [← modelLayout_map, Layout.supp_map]
  exact Set.toFinite _ |>.image f

lemma model_extend {f : S → S'} (h : Q.Extends f P)
    (r : Pair S) (F : Finset (Pair S)) :
    model Q (r.map f) (F.image (Pair.map f)) = model P r F := by
  rw [model_index P _ _ (fun i : F => i.val) (fun _ => by simp),
    model_index Q _ _ (fun i : F => i.val.map f) (fun _ => by simp)]
  simp only [Pair.map]
  rw [← modelLayout_map]
  exact h.sector (model_finite_supp ..) (model_isScore ..) _

lemma model_convex {I : Type} [Fintype I]
    (r : Pair S)
    (p q m : I → Pair S)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hm : ∀ i, Between P.d (p i).site (q i).site (m i).site t)
    (hb : ∀ i, (m i).score ≤ (1-t)*(p i).score+t*(q i).score) :
    model P r (Finset.univ.image m) ≤
      (↑(1-t):EReal)*model P r (Finset.univ.image p) + t*model P r (Finset.univ.image q) := by
  rw [model_index P _ (Finset.univ.image p) p (fun _ => by simp),
    model_index P _ (Finset.univ.image q) q (fun _ => by simp),
    model_index P _ _ m (fun _ => by simp)]
  let sites (p : I → Pair S) (i : Option I) := i.elim r.site (fun j => (p j).site)
  let L := modelLayout none (@some I)
  have h (p : I → Pair S) :
      modelLayout r.site (fun i => (p i).site) = L.map (sites p) :=
    (modelLayout_map none (@some I) (sites p)).symm

  rw [h m,h p,h q]
  refine P.sector_between (Set.toFinite _)
    (model_isScore _ _ _ (fun i => (p i).score))
    (model_isScore _ _ _ (fun i => (q i).score)) ht _ _ _ ?_ ?_
  · rintro (_|i)
    · simp [sites, Between]
    · exact hm i
  · rintro ⟨d,e⟩ -
    dsimp [modelScore]
    have ha := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_right (hb i) (Nat.cast_nonneg (d i))
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at ha
    linarith

lemma model_approx [Price.Geometry] {I : Type} [Fintype I]
    (P : Price W v) (r : Pair S) (p q m : I → Pair S)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (he : ∀ i, (m i).score < (1-t)*(p i).score+t*(q i).score) :
    ∃ d : I → ℝ, (∀ i, 0 ≤ d i ∧
        d i ^ 2 ≤ (1-t)*P.d (p i).site (m i).site^2 +
          t*P.d (q i).site (m i).site^2 -
          t*(1-t)*P.d (p i).site (q i).site^2) ∧
      model P r (Finset.univ.image m) ≤
        (↑(1-t):EReal)*model P r (Finset.univ.image p) +
        t*model P r (Finset.univ.image q) +
        ↑(∑ i, hingeCost (d i) ((1-t)*(p i).score+t*(q i).score-(m i).score)) := by
  obtain ⟨_,Q,hQ,hj⟩ := Price.Geometry.insert_many P
    (fun i => (p i).site) (fun i => (q i).site) _ (fun _ => ht)
  let f : S → S ⊕ I := Sum.inl
  refine ⟨fun i => Q.d (f (m i).site) (.inr i), fun i => ⟨Q.d_nonneg .., ?_⟩, ?_⟩
  · dsimp only
    rw [Q.d_comm]
    simpa only [f,hQ.d] using Price.Geometry.cat Q ht (hj i) (f (m i).site)

  rw [← model_extend hQ, ← model_extend hQ r (Finset.univ.image p),
    ← model_extend hQ r (Finset.univ.image q),
    Finset.image_image,Finset.image_image,Finset.image_image]
  let z (i : I) : Pair (S ⊕ I) := ⟨.inr i,(1-t)*(p i).score+t*(q i).score⟩
  have h := model_attach_many Q (r.map f) (Finset.univ.image z)
    Finset.univ (Pair.map f ∘ m) z
      (fun i hi => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
  refine (model_mono Q _ Finset.subset_union_right).trans (h.trans
    (add_le_add (model_convex _ _ _ z ht hj (fun _ => le_rfl)) ?_))
  rw [ereal_coe_sum]
  exact Finset.sum_le_sum fun i _ =>
    (model_wire Q (z i) ((m i).map f) (.inl (he i))).le
