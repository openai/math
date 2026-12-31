module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Eligible
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tests
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.AmpPack
public import OAI.NumberTheory.Langlands.FundamentalCurve.BinaryResults

/-! Closure assertions of `fc:binary:selection`. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires

open Filter Topology Function Scores
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
  {W : Wires A k} {D : W.Denoms} {X Y Z X' Y' : W.C}
  {f g : G.Z → G.Z → Mor X Y} {U F : Pattern G.Z}

namespace Denoms

theorem Expr.congr (h : D.Expr f) (e : ∀ x y, f x y = g x y) : D.Expr g :=
  funext (fun x => funext (e x)) ▸ h

theorem Selected.congr (h : D.Selected f) (e : ∀ x y, f x y = g x y) : D.Selected g :=
  funext (fun x => funext (e x)) ▸ h

theorem Expr.flip [G.LambdaRules] [D.Laws] (hf : D.Expr f) :
    D.Expr (fun x y => f y x) := by
  induction hf with
  | left h => exact .right h
  | right h => exact .left h
  | add _ _ a b => exact a.add b
  | seq _ _ a b => exact a.seq b
  | amp _ V p a => exact .amp a V p
  | inverse _ l r h a => exact .inverse a (fun _ _ => l _ _) (fun _ _ => r _ _) (fun _ _ => h _ _)
  | limit _ _ h s a =>
    exact .limit _ a (h.pull Prod.swap) (fun _ _ => s _ _)
  | divide _ _ d f t q a b =>
    exact .divide a b (D.flip d) f.flip t.flip
      ⟨fun _ _ => q.seq _ _, fun _ _ p => q.zero _ _ ((Pattern.pos_flip ..).mp p)⟩

theorem Selected.flip [G.LambdaRules] [D.Laws] (hf : D.Selected f) :
    D.Selected (fun x y => f y x) :=
  let ⟨_, p, e⟩ := hf; ⟨_, p, e.flip⟩

variable [W.Laws]

namespace Expr

theorem shift [D.Laws] (hf : D.Expr f) (u v) :
    D.Expr (fun x y => f (u * x) (v * y)) := by
  induction hf with
  | left h => exact (left (h.tr u)).congr (fun _ _ => (W.score.tr_mul _ _ h.rat).symm)
  | right h => exact (right (h.tr v)).congr (fun _ _ => (W.score.tr_mul _ _ h.rat).symm)
  | add _ _ a b => exact a.add b
  | seq _ _ a b => exact a.seq b
  | amp _ V p a => exact .amp a V p
  | inverse _ l r h a => exact .inverse a (fun _ _ => l _ _) (fun _ _ => r _ _) (fun _ _ => h _ _)
  | limit _ _ h s a =>
    exact .limit _ a (h.pull (fun p : G.Z × G.Z => (u * p.1, v * p.2))) (fun _ _ => s _ _)
  | divide _ _ d f t q a b =>
    exact .divide a b (D.shift d u v) (f.shift ..) (t.shift u v)
      ⟨fun _ _ => q.seq _ _, fun _ _ p => q.zero _ _ ((Pattern.pos_shift ..).mp p)⟩

theorem clear {m : Mor X Y} (h : W.score.Clear m) : D.Expr (fun _ _ => m) :=
  (left h.strict).congr (fun _ _ => W.score.tr_clear _ h)

theorem transport {g : G.Z → G.Z → Mor X' Y'}
    (i : IsoA X X') (j : IsoA Y Y') (hi : W.score.Clear i.hom) (hj : W.score.Clear j.hom)
    (e : ∀ x y, f x y ≫ₐ j.hom = i.hom ≫ₐ g x y) :
    D.Expr f ↔ D.Expr g := by
  constructor
  · intro h
    exact ((clear (W.clear_inv hi)).seq (h.seq (clear hj))).congr
      (fun _ _ => by rw [e, i.inv_hom_seq])
  · intro h
    exact (((clear hi).seq h).seq (clear (W.clear_inv hj))).congr
      (fun _ _ => by rw [← e, Mor.seq_assoc, j.hom_inv, Mor.seq_aid])

theorem amp_assoc (V T) :
    D.Expr (fun x y => (f x y ▷ₐ V) ▷ₐ T) ↔ D.Expr (fun x y => f x y ▷ₐ (V ⊗ₒ T)) :=
  transport _ _ (W.clear_tAssoc ..) (W.clear_tAssoc ..)
    (fun _ _ => by rw [tAssoc_nat, tMap_aid])

theorem amp_iso {V T} (h : D.Expr (fun x y => f x y ▷ₐ V))
    (e : IsoA V T) (he : W.score.Clear e.hom) :
    D.Expr (fun x y => f x y ▷ₐ T) := by
  apply (transport ((IsoA.refl X).tensor e) ((IsoA.refl Y).tensor e)
    ((W.clear_aid _).tensor he) ((W.clear_aid _).tensor he) ?_).mp h
  intro x y
  change _ ≫ₐ Y ◁ₐ e.hom = X ◁ₐ e.hom ≫ₐ _
  rw [wr_seq_wl, wl_seq_wr]

theorem amp_more {V} (h : D.Expr (fun x y => f x y ▷ₐ V)) (T) (p : 0 < W.size T) :
    D.Expr (fun x y => f x y ▷ₐ (V ⊗ₒ T)) :=
  (amp_assoc ..).mp (h.amp T p)

theorem selected (h : D.Expr f) : D.Selected f :=
  have p : 0 < W.size (tUnit W.C) := W.size_unit.symm ▸ one_pos
  ⟨_, p, h.amp _ p⟩

end Expr

namespace Selected

theorem clear {m : Mor X Y} (h : W.score.Clear m) : D.Selected (fun _ _ => m) :=
  (Expr.clear h).selected

theorem zero : D.Selected (fun _ _ => (0 : Mor X Y)) := clear W.score.clear_zero

theorem left {m : Mor X Y} (h : W.score.Strict m) :
    D.Selected (fun x _ => W.score.tr x m) := (Expr.left h).selected

theorem right {m : Mor X Y} (h : W.score.Strict m) :
    D.Selected (fun _ y => W.score.tr y m) := (Expr.right h).selected

theorem common {g : G.Z → G.Z → Mor X' Y'} (hf : D.Selected f) (hg : D.Selected g) :
    ∃ V, 0 < W.size V ∧ D.Expr (fun x y => f x y ▷ₐ V) ∧ D.Expr (fun x y => g x y ▷ₐ V) :=
  let ⟨V, p, a⟩ := hf
  let ⟨T, q, b⟩ := hg
  ⟨V ⊗ₒ T, by rw [W.size_tensor]; exact mul_pos p q, a.amp_more _ q,
    (b.amp_more _ p).amp_iso _ (W.clear_tBraid _ _)⟩

theorem add (hf : D.Selected f) (hg : D.Selected g) : D.Selected (f + g) :=
  let ⟨_, p, a, b⟩ := hf.common hg
  ⟨_, p, (a.add b).congr (fun _ _ => (add_tMap ..).symm)⟩

theorem seq {g : G.Z → G.Z → Mor Y Z} (hf : D.Selected f) (hg : D.Selected g) :
    D.Selected (fun x y => f x y ≫ₐ g x y) :=
  let ⟨_, p, a, b⟩ := hf.common hg
  ⟨_, p, (a.seq b).congr (fun _ _ => (wr_seq ..).symm)⟩

theorem neg (hf : D.Selected f) : D.Selected (-f) :=
  (hf.seq (clear (W.clear_aid _).neg)).congr (fun _ _ => by simp)

theorem amp (hf : D.Selected f) (V) : D.Selected (fun x y => f x y ▷ₐ V) := by
  rcases (W.size_nonneg V).eq_or_lt with p|p
  · exact zero.congr (fun _ _ => (W.eq_zero_src (by rw [W.size_tensor, ← p, mul_zero]) _).symm)
  · obtain ⟨T, q, a⟩ := hf
    exact ⟨_, q, (Expr.amp_assoc ..).mpr ((a.amp_more _ p).amp_iso _ (W.clear_tBraid _ _))⟩

theorem of_amp {V} (p : 0 < W.size V) (h : D.Selected (fun x y => f x y ▷ₐ V)) :
    D.Selected f :=
  let ⟨T, q, a⟩ := h
  ⟨V ⊗ₒ T, by rw [W.size_tensor]; exact mul_pos p q, (Expr.amp_assoc ..).mp a⟩

theorem amp_left (hf : D.Selected f) (V) : D.Selected (fun x y => V ◁ₐ f x y) :=
  ((clear (W.clear_inv (W.clear_tBraid X V))).seq
    ((hf.amp V).seq (clear (W.clear_tBraid ..)))).congr
    (fun _ _ => by rw [tBraid_nat, IsoA.inv_hom_seq])

theorem tensor {g : G.Z → G.Z → Mor X' Y'} (hf : D.Selected f) (hg : D.Selected g) :
    D.Selected (fun x y => f x y ⊗ₐ g x y) :=
  ((hf.amp _).seq (hg.amp_left _)).congr (fun _ _ => wr_seq_wl ..)

theorem inverse {g} (hf : D.Selected f)
    (hl : ∀ x y, f x y ≫ₐ g x y = aid _) (hr : ∀ x y, g x y ≫ₐ f x y = aid _)
    (hg : ∀ x y, W.score.Strict (g x y)) : D.Selected g :=
  let ⟨_, p, a⟩ := hf
  ⟨_, p, a.inverse (by simp [← wr_seq, hl]) (by simp [← wr_seq, hr])
    (fun _ _ => (W.whisker _ p).strict (hg _ _))⟩

theorem limit [W.AmpPack] (f : ℕ → G.Z → G.Z → Mor X Y)
    (hf : ∀ n, D.Selected (f n))
    (h : W.score.UnifRank (fun n => uncurry (f n)) (uncurry g))
    (hg : ∀ x y, W.score.Strict (g x y)) : D.Selected g := by
  choose V p e using hf
  obtain ⟨T, q, a⟩ := W.amp_pack V p
  refine ⟨T, q, .limit (fun n x y => f n x y ▷ₐ T) ?_ ((W.embeds_wr _ q).unifRank.mpr h)
    (fun _ _ => (W.whisker _ q).strict (hg _ _))⟩
  intro n
  obtain ⟨_, r, i, b⟩ := a n
  exact ((e n).amp_more _ r).amp_iso i b

theorem shift [D.Laws] (hf : D.Selected f) (u v) :
    D.Selected (fun x y => f (u * x) (v * y)) :=
  let ⟨_, p, e⟩ := hf; ⟨_, p, e.shift u v⟩

end Selected

variable [D.Laws]

theorem Has.selected (h : D.Has U f) : D.Selected f := h.expr.selected

theorem Has.amp_left (h : D.Has U f) (V) (p : 0 < W.size V) :
    D.Has U (fun x y => V ◁ₐ f x y) := by
  have a := D.iso (D.amp h _ p) (tBraid X V).symm _
    (W.clear_inv (W.clear_tBraid ..)) (W.clear_tBraid ..)
  simpa only [tBraid_nat, IsoA.symm_hom, IsoA.inv_hom_seq] using a

namespace Selected

open CategoryTheory.Langlands

variable [G.LambdaRules] [A.Top]

theorem divide {d : G.Z → G.Z → Mor Z Y} {q} (hf : D.Selected f)
    (hd : D.Has U d) (h : U.Envelope F) (ht : G.Tests W.score.nu F f)
    (hq : Quotient U d f q) : D.Selected q := by
  have r x y := (hf.eligible.strict x y).rat
  obtain ⟨V, p, e⟩ := hf
  have a := D.amp hd V p
  refine ⟨V, p, e.divide a.expr a h (((W.embeds_wr V p).tests r).mpr ht) ?_⟩
  exact ⟨fun _ _ => by rw [← wr_seq, hq.seq],
    fun _ _ k => by rw [hq.zero _ _ k, zero_tMap]⟩

theorem exists_division {d : G.Z → G.Z → Mor Z Y} (hf : D.Selected f)
    (hd : D.Has U d) (h : U.Envelope F) (ht : G.Tests W.score.nu F f) :
    ∃ q, D.Selected q ∧ Quotient U d f q :=
  let ⟨_, a⟩ := hd.exists_quotient (ht.mono h.le.2)
  ⟨_, hf.divide hd h ht a, a⟩

theorem tensor_divide {d : G.Z → G.Z → Mor X' Y'} (hf : D.Selected f)
    (hd : D.Has U d) (h : U.Envelope F) (ht : G.Tests W.score.nu F f) :
    ∃ q, D.Selected q ∧ Quotient U (fun x y => Y ◁ₐ d x y) (fun x y => f x y ▷ₐ Y') q := by
  rcases (W.size_nonneg (Y ⊗ₒ Y')).eq_or_lt with p|p
  · have z (g : Mor (X ⊗ₒ Y') (Y ⊗ₒ Y')) : g = 0 :=
      W.score.rank_eq_zero.mp
        (le_antisymm ((W.rank_le_tgt g).trans_eq p.symm) (W.score.rank_nonneg _))
    exact ⟨_, zero, fun x y => (z _).trans (z _).symm, fun _ _ _ => rfl⟩
  rw [W.size_tensor] at p
  have p₁ := pos_of_mul_pos_left p (W.size_nonneg _)
  have p₂ := pos_of_mul_pos_right p (W.size_nonneg _)
  exact (hf.amp Y').exists_division (hd.amp_left Y p₁) h
    (((W.embeds_wr Y' p₂).tests (fun _ _ => (hf.eligible.strict _ _).rat)).mpr ht)

end Selected
end Denoms

variable [W.Laws]

theorem TotalIso.inverse {m : Mor X Y} (i : TotalIso m) (h : W.score.Strict m) :
    ∃ n, m ≫ₐ n = aid _ ∧ n ≫ₐ m = aid _ ∧ W.score.Strict n := by
  obtain ⟨⟨e, rfl⟩, a⟩ := i
  refine ⟨_, e.hom_inv, e.inv_hom, (W.inverse e).rat h.rat, fun p => ?_⟩
  apply Scores.StrictAt.ok
  rw [(W.inverse e).strictAt (h.strictAt p), ← W.score.rank_tan (h.strictAt p)]
  obtain ⟨b, hb⟩ := a p
  rw [← hb, W.rank_iso b, W.rank_iso e]

namespace Denoms

variable [D.Laws] [G.LambdaRules] [A.Top]

theorem Selected.total_inverse (h : D.Selected f) (i : ∀ x y, TotalIso (f x y)) :
    ∃ g, D.Selected g ∧ ∀ x y, f x y ≫ₐ g x y = aid _ ∧ g x y ≫ₐ f x y = aid _ := by
  choose g l r s using fun x y => (i x y).inverse (h.eligible.strict x y)
  exact ⟨_, h.inverse l r s, fun _ _ => ⟨l _ _, r _ _⟩⟩

variable (D)

theorem selection [W.AmpPack] : D.Selection where
  eligible := Selected.eligible
  left := Selected.left
  right := Selected.right
  add := Selected.add
  seq := Selected.seq
  tensor := Selected.tensor
  shift := Selected.shift
  flip := Selected.flip
  inverse := Selected.total_inverse
  limit {X Y g} h s := by
    obtain ⟨f, a, b⟩ := UnifRank.exists_approx (s := W.score) (g := uncurry g)
      (p := fun f => D.Selected (curry f)) fun ε he =>
        let ⟨u, hu, k⟩ := h ε he; ⟨uncurry u, hu, fun _ => k _ _⟩
    exact Selected.limit _ a b s
  amp := Selected.amp
  of_amp := Selected.of_amp
  divide := Selected.exists_division
  tensor_divide := Selected.tensor_divide

end Denoms
end OAI.NumberTheory.Langlands.FundamentalCurve.Wires
