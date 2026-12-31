module
import OAI.NumberTheory.Langlands.Noise.Channel.Distance

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.HeatWire
public import OAI.NumberTheory.Langlands.Noise.Channel
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Pos.CMPositive
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Usual
import OAI.NumberTheory.Langlands.Noise.Channel.More
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.FlagOps

/-!
# Static passive channels
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
   {s : Side} {b : Band}

open EN Lab Noise FinLaw

variable {A B D : Alphabet} {t : ℝ}
 {X Y U V : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
 [Finite U] [Nonempty U] [Finite V] [Nonempty V]
 {x : S.Flag A} {f : A → U → X}

def plays (C : Climate S) (t : ℝ) (P : Channel A X) : S.Flag A :=
  C.embed (dilate t (P.state C.G))

def Sounds (C : Climate S) (t : ℝ) (x : S.Flag A) (f : A → U → X) : Prop :=
  (∀ a, Function.Injective (f a)) ∧
  ∃ P : Channel A X, plays C t P = x ∧ ∀ a, P a = (unif U).map (f a)

lemma Sounds.unique {y : S.Flag A} (hx : Sounds C t x f) (hy : Sounds C t y f) : x = y := by
  obtain ⟨_, P, rfl, hP⟩ := hx
  obtain ⟨_, Q, rfl, hQ⟩ := hy
  exact congrArg _ (Channel.ext fun a ↦ (hP a).trans (hQ a).symm)

private lemma phys (h : C.Valid) : Physical C.G :=
  ⟨h.cone, .inl h.hasSplit, _, h.hasRate⟩

variable [Channels] (h : C.Valid)
include h

lemma Sounds.gate (hx : Sounds C t x f) (g : A.Gate B) (e : X ≃ Y) :
    Sounds C t (S.run g.port x) (fun b u ↦ e (f (g.symm b) u)) := by
  obtain ⟨hi, P, rfl, hp⟩ := hx
  let := h.cone
  refine ⟨fun b ↦ e.injective.comp (hi _), P.relabel g.toEquiv e, ?_, fun b ↦ ?_⟩
  · simp only [plays, (Channel.laws (phys h)).relabel]
    erw [← h.embed_push, push_dilate]
    rfl
  · simp only [Channel.relabel_apply, hp, map_map]; rfl

lemma Sounds.out (hx : Sounds C t x f) (e : X ≃ Y) :
    Sounds C t x (fun a u ↦ e (f a u)) := by
  have := hx.gate h (.refl A) e
  rwa [show (Gate.refl A).port = .refl A from rfl, Rack.run_refl] at this

omit h [Channels] in
lemma Sounds.seed (hx : Sounds C t x f) (e : V ≃ U) :
    Sounds C t x (fun a v ↦ f a (e v)) := by
  obtain ⟨hi, P, rfl, hp⟩ := hx
  refine ⟨fun b ↦ (hi b).comp e.injective, P, rfl, fun b ↦ ?_⟩
  rw [hp, ← map_unif_equiv e, map_map]

lemma Sounds.prod (hx : Sounds C t x f)
    {y : S.Flag B} {g : B → V → Y} (hy : Sounds C t y g) :
    Sounds C t (S.run (.left A B) x + S.run (.right A B) y)
      (fun a (u : U × V) ↦ (f a.1 u.1, g a.2 u.2)) := by
  obtain ⟨hi, P, rfl, hp⟩ := hx
  obtain ⟨hj, Q, rfl, hq⟩ := hy
  let := h.cone
  refine ⟨fun a ↦ (hi _).prodMap (hj _), P.prod Q, ?_, fun b ↦ ?_⟩
  · simp only [plays, (Channel.laws (phys h)).prod]
    erw [← h.embed_tens, ← dilate_tens]
    rfl
  · rw [Channel.prod_apply, hp, hq, unif_prod]
    exact (map_prod _ _ _ _).symm

lemma sounds_zero (A : Alphabet) :
    Sounds C t (0 : S.Flag A) (fun _ (_ : Unit) ↦ ()) := by
  let := h.cone
  refine ⟨fun _ ↦ Function.injective_of_subsingleton _, Channel.blank, ?_,
    fun _ ↦ (map_id _).symm⟩
  simp only [plays, Channel.state_blank (phys h)]
  change C.embed (dilate t (0 : State C.G A)) = 0
  simp [h.embed_zero]

lemma plays_noiseless (A : Alphabet) (ht : 0 ≤ t) :
    plays C t Channel.noiseless = C.thermal A t := by
  let := h.cone
  unfold plays
  rw [Channel.state_noiseless (phys h)]
  change C.embed (dilate t (anchor C.G A 1)) = _
  rw [dilate_anchor _ _ _ ht, mul_one]; rfl

lemma sounds_thermal (A : Alphabet) (ht : 0 ≤ t) :
    Sounds C t (C.thermal A t) (fun a (_ : Unit) ↦ a) :=
  ⟨fun _ ↦ Function.injective_of_subsingleton _, Channel.noiseless,
    plays_noiseless h A ht, fun _ ↦ (map_const ..).symm⟩

lemma Sounds.left (hx : Sounds C t x f) (B : Alphabet) :
    Sounds C t (S.run (.left A B) x) (fun a ↦ f a.1) := by
  have := ((hx.prod h (sounds_zero h B)).seed (.symm (.prodPUnit _))).out h (.prodPUnit _)
  rwa [Rack.run_zero, add_zero] at this

lemma Sounds.run (hx : Sounds C t x f) (p : Port A B) :
    Sounds C t (S.run p x) (fun a ↦ f (p.get a)) := by
  obtain ⟨p,rfl⟩ := p.exists_piece
  rw [Piece.port, Rack.run_trans]
  exact (hx.left h _).gate h _ (.refl _)

omit h [Channels] in
private lemma tiny {g : A → U → X} {P Q : Channel A X} {ε : ℝ}
    (hp : ∀ a, P a = (unif U).map (f a)) (hq : ∀ a, Q a = (unif U).map (g a))
    (hi : ∀ a, Function.Injective (f a)) (hj : ∀ a, Function.Injective (g a))
    (hc : Usual ε (fun p : A × U ↦ ∃ u, f p.1 p.2 = g p.1 u)) :
    P.tv Q ≤ ε := by
  let s : Set (A × U) := {p | ¬ ∃ u, f p.1 p.2 = g p.1 u}
  refine le_trans (b := (unif (A × U)).prob s) ?_ ?_
  · rw [unif_prod, prob, expect_prod]
    refine expect_mono _ fun a _ ↦ ?_
    let k := {x | P a x ≤ Q a x}
    rw [tv_comm, tv_eq_prob_sub]
    refine (sub_le_sub_right (prob_le_one (Q a) k) _).trans ?_
    change 1 - (P a).prob k ≤ _
    rw [hp, prob_map, prob]
    nth_rw 1 [← expect_const (unif U) 1]
    rw [← expect_sub]
    refine expect_mono _ fun u _ ↦ ?_
    by_cases h' : (a,u) ∈ s
    · rw [Set.indicator_of_mem h']
      exact sub_le_self 1 (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    obtain ⟨v,hv⟩ : ∃ v, f a u = g a v := not_not.mp h'
    have hu : f a u ∈ k := by
      change P a _ ≤ Q a _
      rw [hp, map_apply_of_injective _ _ (hi _), hq, hv, map_apply_of_injective _ _ (hj _)]
      simp [unif_apply]
    simp [h', hu]
  · rwa [prob_unif, Nat.card_coe_set_eq, div_le_iff₀ (by exact_mod_cast Nat.card_pos)]

omit [Channels] in
lemma dist_plays (P : Channel A X) (Q : Channel A Y) (ht : 0 ≤ t) :
    dist (plays C t P) (plays C t Q) = t * dist (P.state C.G) (Q.state C.G) := by
  let := h.cone
  erw [plays, plays, h.dist_embed, dist_dilate _ _ ht]
  rfl

lemma Sounds.close {g : A → U → X} {y : S.Flag A} {ε : ℝ}
    (hx : Sounds C t x f) (hy : Sounds C t y g)
    (hc : Close ε f g) (ht : 0 ≤ t) :
    dist x y ≤ t * (2 * √(4 * √ε + ε * bulk (ofFinite X))) := by
  obtain ⟨e,hc⟩ := hc
  obtain ⟨hi,P,rfl,hp⟩ := hx.out h e
  obtain ⟨hj,Q,rfl,hq⟩ := hy
  rw [dist_plays h _ _ ht]
  refine mul_le_mul_of_nonneg_left (((Channel.laws (phys h)).tv h.hasRate P Q).trans ?_) ht
  rw [one_mul]
  change 2 * √(4 * √(P.tv Q) + P.tv Q * bulk (ofFinite X)) ≤ _
  have := tiny hp hq hi hj hc
  have := bulk_nonneg (ofFinite X)
  gcongr

section
variable {Z : Type} [Finite Z] [AddCommGroup Z] (n : Pos.Noise Z)

def hum (C : Climate S) (t : ℝ) (n : Pos.Noise Z) : S.Flag (ofFinite Z) :=
  plays C t (Channel.additive ((unif n.D).map n.jitter))

omit h [Channels] in
lemma sounds_hum (C : Climate S) (t : ℝ) :
    Sounds C t (hum C t n) n.read := by
  refine ⟨fun z _ _ e ↦ n.jitter.injective (add_left_cancel e), _, rfl, fun _ ↦ ?_⟩
  rw [Channel.additive_apply, map_map]; rfl

lemma dist_hum (ht : 0 ≤ t) :
    dist (hum C t n) (C.thermal _ t) ≤ t * (2 * √(bulk (ofFinite n.D))) := by
  rw [hum, ← plays_noiseless h _ ht, dist_comm, dist_plays h _ _ ht]
  refine mul_le_mul_of_nonneg_left ?_ ht
  change dist ((Channel.noiseless (α := Z)).state _) _ ≤ _
  rw [← Channel.additive_single_zero, ← one_mul (bulk _)]
  apply Channel.dist_additive_list (phys h) h.hasRate (unif n.D) (fun _ ↦ 0) n.jitter
    (map_const ..) rfl (s := Finset.univ.map n.jitter)
  · simp
  · have hn : 0 < (Nat.card n.D : ℝ) := by exact_mod_cast Nat.card_pos
    rw [Finset.card_map, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact le_of_eq (exp_log hn).symm
end

lemma Sounds.join (hx : Sounds C t x f)
    {y : S.Flag B} {g : B → V → Y} (hy : Sounds C t y g)
    {p : Port A D} {q : Port B D} (pq : p.Apart q) :
    Sounds C t (S.run p x + S.run q y)
      (fun d (s : U × V) ↦ (f (p.get d) s.1, g (q.get d) s.2)) := by
  have := (hx.prod h hy).run h pq.pair
  rwa [Rack.run_add, ← Rack.run_trans, ← Rack.run_trans, pq.left_pair, pq.right_pair] at this

lemma Sounds.join_tag (hx : Sounds C t x f)
    {p : Port A D} {q : Port B D} (qp : q.Apart p) (ht : 0 ≤ t) :
    Sounds C t (C.tag q t + S.run p x)
      (fun d u ↦ (q.get d, f (p.get d) u)) :=
  ((sounds_thermal h B ht).join h hx qp).seed (.symm (.punitProd _))

omit [Channels]

def Inn (C : Climate S) (x : S.Flag A) : Prop := ∃ y, C.embed y = x

omit h in
lemma Sounds.inn (hx : Sounds C t x f) : Inn C x := by
  obtain ⟨_,_,rfl,_⟩ := hx
  exact ⟨_,rfl⟩

lemma Inn.tag (p : Port A B) (t : ℝ) : Inn C (C.tag p t) :=
  ⟨_, (h.tag_eq ..).symm⟩

lemma Inn.run (hx : Inn C x) (p : Port A B) : Inn C (S.run p x) := by
  obtain ⟨x,rfl⟩ := hx
  exact ⟨_, (h.run_embed ..).symm⟩

lemma Inn.add {y : S.Flag A} (hx : Inn C x) (hy : Inn C y) : Inn C (x + y) := by
  obtain ⟨_,rfl⟩ := hx
  obtain ⟨_,rfl⟩ := hy
  exact ⟨_, h.embed_coneAdd ..⟩

lemma Inn.tail (hx : Inn C x) : Tail x (4 * dist x 0) := by
  obtain ⟨_,rfl⟩ := hx
  exact tail_embed h _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
