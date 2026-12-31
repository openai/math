module

public import OAI.NumberTheory.Langlands.Tensor.Branching.MaskTransform
public import OAI.NumberTheory.Langlands.Tensor.Branching.Packet
public import OAI.NumberTheory.Langlands.Tensor.Branching.Wire
public import OAI.NumberTheory.Langlands.Tensor.Branching.Twist

/-!
# Decoding the packet from simultaneous wires

Letter: independent fixed-histogram word for each mask and page.
Each mask has positions (bundles of wires) bearing the symbols of
its word. The permutation for the letter matches positions across pages
so that the symbols agree and the two masks differ exactly there.
This is possible since word histograms agree.

Here a symbol selects a packet sent out to the different terminal
bundles (one per folding direction; the same word is used on each).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Branching.MaskDeck

open Classical Finset

variable {A : Type} {n : ℕ} {c : A → Fin (n+1)}

public abbrev Letter (c : A → Fin (n+1)) := Bool × Mask A → Word c
public abbrev Stage (A : Type) (n : ℕ) := Mask A × Fin n

private def reorder (w : Word c) (l : Letter c) (b : Bool) : Equiv.Perm (Stage A n) where
  toFun s := (s.1, w.reorder (l (b,s.1)) s.2)
  invFun s := (s.1, (w.reorder (l (b,s.1))).symm s.2)
  left_inv s := by simp
  right_inv s := by simp

private def reflect (w : Word c) : Equiv.Perm (Stage A n) where
  toFun s := (toggle (w.val s.2) s.1,s.2)
  invFun s := (toggle (w.val s.2) s.1,s.2)
  left_inv s := by simp [toggle_twice]
  right_inv s := by simp [toggle_twice]

variable [Nonempty (Word c)]

private def matchStage (l : Letter c) : Equiv.Perm (Stage A n) :=
  let w := Classical.arbitrary (Word c)
  ((reorder w l true).symm.trans (reflect w)).trans (reorder w l false)

private theorem matchSpec (l : Letter c) (s : Stage A n) :
    let t := matchStage l s
    (l (false,t.1)).val t.2 = (l (true,s.1)).val s.2 ∧
    t.1 = toggle ((l (true,s.1)).val s.2) s.1 := by
  obtain ⟨s,rfl⟩ := (reorder (Classical.arbitrary (Word c)) l true).surjective s
  simp only [matchStage,Equiv.trans_apply, Equiv.symm_apply_apply]
  simp [reorder,reflect, Word.reorder_apply]

variable {E I : Type}

private abbrev B (I A : Type) (n : ℕ) := I × Stage A n
private abbrev S (E I A : Type) (n : ℕ) := E × B I A n

private def g (l : Letter c) : Equiv.Perm (B I A n) :=
  Equiv.prodCongr (Equiv.refl _) (matchStage l)

private def h (l : Letter c) : Equiv.Perm (S E I A n) :=
  Equiv.prodCongr (Equiv.refl _) (g l)

variable [Fintype A] [Fintype E] [Fintype I]

variable (I c) in
private def deck (k : ℕ) : Deck I where
  P := B I A n × Fin k
  B := B I A n
  Letter := Letter c
  length := k
  bundle := Prod.fst
  slot := Prod.snd
  sep _ _ := Prod.ext
  index := Prod.fst
  perm l := Equiv.prodCongr (g l) (Equiv.refl _)
  perm_slot _ _ := rfl
  perm_bundle l _ _ := (g l).injective.eq_iff
  perm_index _ _ := rfl

variable {X Y K δ : Type} [Field K]
  {k : ℕ} (enc : (Fin k → Bool) ≃ Bool × δ)
  (x : Bool → E → X) (f : Fold I X Y)

private def fmt : Format X (E → Bool) :=
  .pi fun e => wireFmt (x false e) (x true e)

private def y (t : Bool × S E I A n) : Y :=
  f.atSite t.2.2.1 (x t.1 t.2.1)

set_option backward.isDefEq.respectTransparency.types false in
private def row :
    (deck c I k).Row (E → Bool) ≃ Letter c × (S E I A n → Bool × δ) where
  toFun a := (a.1, fun s => enc (fun j => a.2 (s.2,j) s.1))
  invFun z := (z.1, fun p e => enc.symm (z.2 (e,p.1)) p.2)
  left_inv a := by simp
  right_inv z := by simp

private def sym (t : Bool × S E I A n) (l : Letter c) : A :=
  (l (t.1,t.2.2.2.1)).val t.2.2.2.2

private theorem hl (hx : ∀ b e, f.page (x b e) = b)
    (s : S E I A n) a b
    (hab : ((deck c I k).twistFormat f (fmt x)).eqAt (y x f (false,s)) a b) :
    (row enc a).2 s = (row enc b).2 s := by
  apply congrArg enc
  funext j
  have h := hab.2 (s.2,j) (x false s.1) rfl s.1
  rw [hx] at h
  exact h (by simp)

private theorem hr (hx : ∀ b e, f.page (x b e) = b)
    (s : S E I A n) a b
    (hab : ((deck c I k).twistFormat f (fmt x)).eqAt (y x f (true,s)) a b) :
    (row enc a).2 (h (row enc a).1 s) = (row enc b).2 (h (row enc b).1 s) := by
  apply congrArg enc
  funext j
  have h := hab.2 (s.2,j) (x true s.1) rfl s.1
  rw [hx] at h
  exact h (by simp)

variable [Fintype δ]
  (τ : Bool → E → Equiv.Perm I)
  (z : E × I → Y) (v : E × I → A → δ → K)

private def u (s : S E I A n) (b : Bool) : A → δ → K :=
  v (s.1,τ b s.1 s.2.1)

private def bij :
    Bool × S E I A n ≃ (Bool × Mask A) × Fin n × E × I where
  toFun
    | (b,e,i,q,j) => ((b,q),j,e,τ b e i)
  invFun
    | ((b,q),j,e,i) => (b,e,(τ b e).symm i,q,j)
  left_inv t := by simp
  right_inv t := by simp

private theorem reindex {R U L : Type} [Fintype R] [Fintype U] [Fintype L]
    (o : Y) {r : R → Y} {s : U → Y}
    {v : R → L → δ → K} {w : U → L → δ → K}
    (e : R ≃ U) (hs : ∀ i, s (e i) = r i) (hw : ∀ i, w (e i) = v i) :
    broadcast o r v = broadcast o s w := by
  let b : (L × (R → δ)) ≃ (L × (U → δ)) :=
    ⟨fun a => (a.1,a.2 ∘ e.symm), fun a => (a.1,a.2 ∘ e),
      by intro; simp [Function.comp_def], by intro; simp [Function.comp_def]⟩
  refine Test.mk_equiv b ?_ ?_
  · intro y a c
    simp only [star,Format.prod_eqAt,Format.pi_eqAt,Format.single_eqAt]
    rw [← e.forall_congr_right]
    simp [hs,b]
  · intro a
    rw [← Equiv.prod_comp e]; simp [hw,b]

set_option backward.isDefEq.respectTransparency.types false in
omit [Nonempty (Word c)] in
private theorem packet_pow (hz : ∀ b e i, f.atSite i (x b e) = z (e,τ b e i)) :
    packet f.origin z v c ^ (2*Fintype.card (Mask A)) =
      broadcast f.origin (y x f) (fun t (l : Letter c) =>
        u τ v t.2 t.1 (sym t l)) := by
  rw [show 2*Fintype.card (Mask A) = Fintype.card (Bool × Mask A) by simp,
    packet,broadcast_pow]
  exact (reindex f.origin (bij τ) (fun t => (hz _ _ _).symm) (fun _ => rfl)).symm


public theorem exists_deck {p : Price Y K} (hp : p.Law .trivial)
    (hx : ∀ b e, f.page (x b e) = b)
    (hz : ∀ b e i, f.atSite i (x b e) = z (e,τ b e i))
    (d : ℕ) (hδ : Fintype.card δ = 2^d) :
    ∃ g : Deck I, ∃ b : ℕ, 0 < b ∧ g.length = d+1 ∧
      Fintype.card g.B = Fintype.card I * (b * n) ∧
      Fintype.card g.P = Fintype.card g.B * (d+1) ∧
      Fintype.card g.Letter ≤ Fintype.card A ^ (n * (2*b)) ∧
      p (packet f.origin z v c ^ (2*b)) ≤
        p (g.twist f (∏ e, wire (x false e) (x true e))) := by
  let g := deck c I (d+1)
  let enc : (Fin (d+1) → Bool) ≃ Bool × δ :=
    Fintype.equivOfCardEq (by simp [hδ,pow_succ,mul_comm])
  have : Nonempty δ := Fintype.card_pos_iff.mp (by rw [hδ]; positivity)
  refine ⟨g,Fintype.card (Mask A), Fintype.card_pos,rfl,?_,?_,?_,?_⟩
  · change Fintype.card (I × Mask A × Fin n) = _
    simp
  · change Fintype.card (g.B × Fin (d+1)) = _
    simp

  · change Fintype.card (Bool × Mask A → Word c) ≤ _
    rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,pow_mul _ n]
    exact Nat.pow_le_pow_left
      ((Fintype.card_subtype_le (fun a : Fin n → A => histogram a = c)).trans (by simp)) _
  · rw [packet_pow x f τ z v hz]
    simp_rw [wire]
    rw [←Test.mk_pi, g.twist_mk, show g.entries (tpi (fun _ : E => fun _ : Bool => (1:K))) =
      (fun _ => 1) from by ext; simp [Deck.entries,tpi]]
    exact mask_le hp f.origin (g.twistFormat f (fmt x)) (row enc) (y x f) h
      (fun _ _ r => r.1 rfl) (hl enc x f hx) (hr enc x f hx)
      sym (fun s => s.2.2.1) (u τ v)
      (fun l s => (matchSpec l s.2.2).1) (fun l s => (matchSpec l s.2.2).2) (fun _ _ => rfl)

end OAI.NumberTheory.Langlands.Tensor.Branching.MaskDeck
