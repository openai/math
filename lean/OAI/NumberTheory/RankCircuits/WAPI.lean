module

public import OAI.NumberTheory.RankCircuits.WCompiler
public import OAI.NumberTheory.RankCircuits.WTag

/-!
# W seam specifications

Temporary hypotheses for pressure desks. To be proved.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set Filter Topology
open scoped NumberField

variable {S : Scene} {p : Nat.Primes} {α β : Type}

/-- Explicit form of one compiled test's target. -/
def WLabel.Accepts (l : WLabel S) (N : Word S (Cp p) α → ℝ)
    (f : α → Ainf p) (j : ℤ) (h d : ℝ) (n : ℕ) : Prop :=
  let t := l.test f j 0 h d n
  Meets N t.word t.F t.U (fun r => t.h + t.d*r)

/-- Label for a single p-shell. -/
def WLabel.shell (p : Nat.Primes) (F : Frame S) (a : ℝ) (ha : 0 < a) (k : ℕ) : WLabel S where
  F := F
  U := strip a (p.val * a)
  cell := F.slab_cell ⟨a, _, ha, by
    simpa using mul_lt_mul_of_pos_right (show 1 < (p.val : ℝ) by
      exact_mod_cast p.property.one_lt) ha⟩
  pos := ⟨a,p.val*a,ha,Subset.rfl⟩
  k := k

namespace World


/-- transport to center+e, possibly also extending -/
def Shift (w w' : World S p α) (e : ℝ) : Prop :=
  ∀ (F : Frame S) (U : Set F.M) (h : IsCell U), HBd U → ∀ b,
    (∀ q ∈ U, e*q.fst ≤ b) → ∀ v : Word S (Cp p) α,
      w'.N (v.cut F U h) ≤ Real.exp b * w.N (v.cut F U h)

lemma proj_eq_zero_iff (w : World S p α) (F : Frame S) {U : Set F.M}
    (h : IsCell U) (f : α → Ainf p) :
    w.proj F U f = 0 ↔ ∀ j : ℤ,
      w.N ((Word.leaf (fun a => W.ghost j (f a))).cut F _
        (h.smul (Model.scale_pos p j))) = 0 := by
  simp only [N,Model.Symbol.eval,norm_eq_zero]
  have g (j) : W.ghost j (w.proj F U f) = _ := Eq.trans
    (w.M.ghost_e F h _ j) (congrArg _ (w.x.ghost_wval f j))
  simp only [← g]
  constructor
  · intro e j; rw [e,map_zero]
  · intro e; exact W.ext fun j => by rw [e,map_zero]

lemma hit_map (w : World S p α) (f : α → β) (l : WLabel S) (h d) (g) :
    (w.map f).Hit l h d g ↔ w.Hit l h d (g ∘ f) := by
  change w.M.Clears _ _ _ _ _ ((w.x.map f).wval g) ↔ _
  rw [Model.Symbol.wval_map]
  rfl


/-- main scalar spectral placeholders -/
class Rules (S : Scene) (p : Nat.Primes) : Prop where
  accepts {α : Type} (w : World S p α) (l : WLabel S) (j : ℤ) (h d) (hj : l.Ready p j h d) (f) :
    w.Hit l h d f ↔ ∀ n < l.k, l.Accepts w.N f j h d n

  hit_mono {α : Type} {w : World S p α} {l : WLabel S} {h d h' d' : ℝ} {k : ℕ} {f} :
    w.Hit l h d f → k ≤ l.k →
    (∀ q ∈ l.U, h' + q.fst*d' ≤ h + q.fst*d) → w.Hit {l with k} h' d' f

  hit_free {α : Type} (w : World S p α) (l : WLabel S) (h d) (f) :
    (∀ q ∈ l.U, h + q.fst*d ≤ 0) → w.Hit l h d f

  shift_hit {α : Type} {w w' : World S p α} {e} {l : WLabel S} {h d f} :
    w.Shift w' e → w.Hit l h d f → w'.Hit l h (d - e) f

  shift_carries {α : Type} {w w' : World S p α} {e} :
    w.Shift w' e → w.Carries id w' id

  carries_closed {α β X : Type} {f : α → X} {g : β → X}
      {w : World S p α} {w' : World S p β} :
    w'.N ∈ closure (World.N '' {u | w.Carries f u g}) → w.Carries f w' g


  /-- Information sampled in the first k digits of an integer signal.
  This form interfaces to Arena.copy_bit. -/
  digit {α : Type} {w : World S p α} : w.Forward →
    ∀ (x : α → ℤ) {a} (ha : 0 < a) (k : ℕ) (F : Frame S) {d}, 0 ≤ d →
    w.Hit (.shell p F a ha k) 0 d (fun j => x j) →
    ∀ (z : α → Bool), (∀ i j, x i ≡ x j [ZMOD ((p.val : ℤ)^k)] → z i = z j) →
    ∀ b : Band,
      w.N ((Word.leaf (fun j => if z j then 1 else 0)).cut F (F.slab b)
        (F.slab_cell b)) ≤ Real.exp (-(d*b.a))

  /-- Small-distance digit probe free from quietthrough. -/
  quiet_hit {α : Type} {w : World S p α} (f) (l : WLabel S) :
    w.QuietThrough f l.k → ∃ d > 0, w.Hit l 0 d f

  /-- Quiet observed through joint residues of tuple. -/
  quiet_residue {α ι X : Type} [Finite α] {w : World S p α} :
    w.Forward → ∀ (x : ι → α → ℤ) (k : ι → ℕ),
      (∀ i, w.QuietThrough (fun j => x i j) (k i)) →
      ∀ z : α → X,
      (∀ j j', (∀ i, x i j ≡ x i j' [ZMOD ((p.val : ℤ)^(k i))]) → z j = z j') →
      w.Quiet z


  /-- Quiet observed from A projections of integral payloads mod residue. -/
  quiet_mod {α ι X : Type} [Finite α] {w : World S p α} :
    w.Forward → ∀ (x : ι → α → Cp p), (∀ i j, ‖x i j‖ ≤ 1) →
      ∀ (F : Frame S), (∀ i (b : Band),
        w.N ((Word.leaf (x i)).cut F _ (F.slab_cell b)) < 1) →
      ∀ z : α → X,
      (∀ j j', (∀ i, ‖x i j - x i j'‖ < 1) → z j = z j') →
      w.Quiet z

/-- Tag transport placeholder -/
class TagRules (S : Scene) (p : Nat.Primes) : Prop where
  carries_tag {α β K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
      {w : World S p α} {w' : World S p β} {F : Frame S} {U : Set F.M}
      {v : FinEmb K p} {n : ℕ} {x : α → 𝓞 K} {y : β → 𝓞 K} :
    w.Carries x w' y → IsCell U → HBd U →
      w.Tag F U v n x → w'.Tag F U v n y

end World

class WAPI : Prop where
  rules (S : Scene) (p : Nat.Primes) : World.Rules S p
  tagRules (S : Scene) (p : Nat.Primes) : World.TagRules S p

attribute [instance] WAPI.rules WAPI.tagRules

end OAI.NumberTheory.RankCircuits.Spectrum
