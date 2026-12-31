module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Opening
public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block.Pay

/-!
# Scenes and spectator discounts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

open CategoryTheory.Langlands

open scoped Ac
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    [Abel C] [Abel D] [Abel M] [Measured D] [LengthComplete D]
    [TensorMeasured D] {W : Backstage C M} {f : TFun C D}
    {N J L S : Type} [Fintype N] [Fintype J] [Finite S]
variable [TensorExact C] [LinearOrder N] [Finite L] [LinearOrder L]
    {B : Book M J L} {q : Params}

open Recording Block Equiv

structure Scene (f : TFun C D) (B : Book M J L) (q : Params)
    (T : Script W N L) (l : N → L) : Prop extends Regime W f B q where
  ready : T.Ready
  chip (i : N) : (chip f (T.cells l i)).Works B q

@[instance_reducible]
def narrow {I : Type} (T : Script W N L) (e : I → N) : Script W I L :=
  ⟨T.left ∘ e,T.right,fun i => T.page (e i)⟩

variable {H : Type} [Finite H]

section
variable (T : Script W N L) (X : S → C) (p : S → Perm N)
    {f : TFun C D} (F : Score (Sb (bipro fun s => f (X s)))) (l : N → L)

abbrev showAt (w : List (Reveal S H)) :=
  Reveal.path (T.desk.run f p F l) w

/-- Product belonging to the revealed slots. -/
abbrev shard (f : TFun C D) {K : Type} [Finite K] (u : K → N) :=
  pack f (fun k => T.cells l (u k))

end

namespace Scene
variable {T : Script W N L} {X : S → C} {p : S → Perm N} {l : N → L}
    {F : Score (Sb (bipro fun s => f (X s)))}

section
omit [LengthComplete D] [TensorMeasured D] [TensorExact C] [LinearOrder N]
omit [Fintype N] in
lemma narrow_scene {I : Type} (h : Scene f B q T l)
    (e : I → N) : Scene f B q (narrow T e) (l ∘ e) :=
  ⟨h.toRegime,fun i => h.ready (e i), fun i => h.chip (e i)⟩

omit [Finite S] in
lemma works (h : Scene f B q T l) (X : S → C) (p : S → Perm N) :
    ∀ s, (trays f T X p l s).Works B q :=
  panel_works X p h.toRegime h.chip

lemma works_all (h : Scene f B q T l) (X : S → C) (p : S → Perm N) :
    (sum (trays f T X p l)).Works B q :=
  Works.sum h.toRegime (h.works X p)

end

variable [HasReveals]

lemma plays (h : Scene f B q T l) : Plays T.desk f p F l :=
  HasReveals.plays _ _ (T.ready_desk h.ready h.good) h.exact ..

lemma range (h : Scene f B q T l)
    {a b} (hf : F.InRange a b) (w : List (Reveal S H)) (p : S → Perm N) :
    (showAt T X p F l w).InRange a b :=
  Reveal.path_inRange (h.plays.inRange hf) w

lemma displacement [QLinear D] (h : Scene f B q T l)
    {a b} (hf : F.InRange a b) {w : List (Reveal S H)}
    (loss : ∀ k ∈ w, Reveal.Loss k F 1) :
    (T.desk.run f p F l).nd2 (showAt T X p F l w) ≤ 2 * √w.length := by
  simpa using HasReveals.displacement (h.plays.inRange hf).l2 w 1 zero_le_one
    (fun k hk => h.plays.loss (loss k hk))

variable {I K : Type} [Fintype I] [Fintype K] [LinearOrder I] [LinearOrder K]

private lemma beside (h : Scene f B q T l)
    (k : Reveal S H) (j : H)
    (e σ : I ⊕ K ≃ N)
    (hl : StrictMono fun i => e (.inl i))
    (hr : StrictMono fun i => e (.inr i))
    (g : k.fiber j → Perm I) (fac : ∀ s, Spectator.Factors e σ (p s.val) (g s))
    (hf : F.InRange (-q.R) q.R)
    (lift : ∀ t, ∃ U, f.biproCut U = F.ge t) (loss : k.Loss F 1)
    (w : List (Reveal S H))
    (P : Script W I L) (same : narrow T (fun i => e (.inl i)) = P) :
    let m := fun i => l (e (.inl i))
    let V := k.restrict X j
    Beside σ (bin k (trays f T X p l) j) (k.read (showAt T X p F l w) j)
      (sum (trays f P V g m))
      (showAt P V g (k.read F j) m (w.map (fun a => a.reindex Subtype.val)))
      (shard T l f (fun i => e (.inr i))) := by
  subst P
  intro m V
  exact panel_beside h.good V (fun s => p s.val) (T.cells l) e σ g fac _ _
    (h.plays.spectator w k j e σ g 1 hf.l2 lift loss zero_le_one fac hl hr)

/-- Along one corner coordinate only the inr slots vary in the script;
the inl part is a fixed spectator. Fix one bin of the reveal. Input
small variance of the varying part, and its mean and mean movement. -/
theorem discount [DecidableEq J]
    (T : (J → Bool) → Script W N L) (h : ∀ ξ, Scene f B q (T ξ) l)
    (hs : Fintype.card N ≤ q.R ^ 2)
    (k : Reveal S H) (j : H)
    (e σ : I ⊕ K ≃ N)
    (hl : StrictMono fun i => e (.inl i))
    (hr : StrictMono fun i => e (.inr i))
    (hf : F.InRange (-q.R) q.R)
    (lift : ∀ t, ∃ U, f.biproCut U = F.ge t) (loss : k.Loss F 1)
    (w : List (Reveal S H))
    (fac : ∀ (s : k.fiber j) r, p s.val (e (.inr r)) = σ (.inr r))
    (fixed : ∀ ξ η, narrow (T ξ) (fun i => e (.inl i)) =
      narrow (T η) (fun i => e (.inl i)))
    (z : N → Dial L) {v μ Δ : ℝ}
    (small : ∀ ξ,
      let Y := shard (T ξ) l f (fun i => e (.inr i))
      0 < len D Y.out ∧
      Y.Steady (B.resting q) q.R μ v ∧
      Y.Steady (B.rates q (fun i => z (σ (.inr i))) (corner ξ)) q.R (μ+Δ) v) :
    Discount B q
      (fun ξ => bin k (trays f (T ξ) X p l) j)
      (fun ξ => k.read (showAt (T ξ) X p F l w) j)
      z Δ (8 + 4*(v+μ^2)) := by
  choose g hg using fun s : k.fiber j => Spectator.factors_of_fixed e σ (p s.val) (fac s)
  let eL := fun i => e (.inl i)
  let P := narrow (T default) eL
  let V := k.restrict X j
  have hp : Scene f B q P (l ∘ eL) := (h default).narrow_scene _
  refine Block.discount (μ := μ) (fun ξ => bin k (trays f (T ξ) X p l) j)
    (fun ξ => Works.bin (h ξ).toRegime ((h ξ).works X p) k j)
    (fun ξ => k.read (showAt (T ξ) X p F l w) j)
    (fun ξ => (k.read_inRange ((h ξ).range hf w p) j).bounded)
    z (hp.works_all V g) ?_
    (hp.range (X := V) (k.read_inRange hf j)
      (w.map (fun a => a.reindex Subtype.val)) g)
    (fun ξ => shard (T ξ) l f (fun i => e (.inr i)))
    (fun ξ => (small ξ).1) σ (fun ξ => (small ξ).2.1) (fun ξ => (small ξ).2.2)
    (fun ξ => (h ξ).beside k j e σ hl hr g hg hf lift loss w P (fixed ξ default))
  exact (Nat.cast_le.mpr (Fintype.card_le_of_injective _ hl.injective)).trans hs

end Scene
end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
