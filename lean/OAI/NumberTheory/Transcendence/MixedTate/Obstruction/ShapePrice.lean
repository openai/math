module

public import OAI.NumberTheory.Transcendence.MixedTate.Obstruction.ShapeScene
import OAI.NumberTheory.Transcendence.PadicLogarithms.Obs.Refined

/-!
# Model prices

Embed into the existing P5 chain format, padding endpoints and
inserting identity gates. Use its refined price analysis. Then
restrict locally.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Shape

open Tensor Real Dual

open PadicLogarithms.Obs (foldOut chain_product chain Box)

section Fold

variable {S X : Type} [Fintype S] [DecidableEq S]

lemma foldOut_list {n : ℕ} (A : Fin n → Matrix S S ℂ) (r : Matrix X S ℂ) :
    foldOut A r = r * (List.ofFn A).reverse.prod := by
  induction n generalizing r with
  | zero => simp [foldOut]
  | succ n ih =>
    rw [foldOut, ih, List.ofFn_succ' A]
    simp [Matrix.mul_assoc]

lemma prod_pad {M : Type} [Monoid M] {k n : ℕ} {e : Fin k → Fin n}
    (he : StrictMono e) (A : Fin n → M) (h : ∀ j ∉ Set.range e, A j = 1) :
    (List.ofFn A).reverse.prod = (List.ofFn (A ∘ e)).reverse.prod := by
  classical
  let p (j) := decide (j ∈ Set.range e)
  have order : List.ofFn e = (List.ofFn id).filter p := by
    refine List.Pairwise.eq_of_mem_iff (List.pairwise_ofFn.mpr he)
      (List.pairwise_filter.mpr (List.pairwise_ofFn.mpr (fun _ _ hij _ _ => hij))) ?_
    simp [p, Set.mem_range]
  have eq (l : List (Fin n)) :
      (l.map A).reverse.prod = ((l.filter p).map A).reverse.prod := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      by_cases b : j ∈ Set.range e
      · have : p j = true := by simpa [p] using b
        simp [this, ih]
      · have : p j = false := by simpa [p] using b
        simp [this, ih, h _ b]
  simpa only [← order, List.map_ofFn, Function.comp_id] using eq (List.ofFn id)

end Fold

open MvPolynomial in
lemma packet_pull {I J : Type} [Finite I]
    {L : Layout Plane I} {M : Layout Plane J} {B p : ℝ} {U : I → ℂ}
    {f : J → I} (hf : M.Local L f)
    (h : U ∈ packet L B p) : U ∘ f ∈ packet M B p := by
  let P (j) : MvPolynomial I ℂ := X (f j)
  have eq (V : I → ℂ) : eval V ∘ P = V ∘ f := funext fun _ => eval_X ..
  rw [← eq]
  apply eval_mem_packet h
  intro a ha
  rw [eq]
  have hs : Atom (TP M) B p (a ∘ f) :=
    ⟨fun _ => ha.integral _, fun _ _ => ha.house _ _, fun _ => (ha.cheap _).pull hf⟩
  exact hs.mem_packet

namespace Form

variable (t : Form)

lemma base_floor : t.U / (4 : ℝ) ≤ t.fmt.base :=
  t.n_lo.trans (le_add_of_nonneg_right t.fmt.logd)

def endpoint : Fin t.m ↪ t.fmt.End :=
  Classical.choice <| Function.Embedding.nonempty_of_card_le <| by
    rw [← Nat.cast_le (α := ℝ), ← rpow_bits t.fmt.End, ← bits_le_iff, t.fmt.bits_end]
    exact t.bits_m.trans t.base_floor

def slack (sg : Bool) (i : t.In) : t.fmt.Entry :=
  (t.endpoint i.1, t.endpoint i.2.1,
    Function.extend t.double (fun j => i.2.2 (visit sg j)) (fun _ => 0))

lemma pick (sg : Bool) (i : t.In) (j : Fin t.k) :
    (t.slack sg i).2.2 (t.double j) = i.2.2 (visit sg j) :=
  t.mono.injective.extend_apply (fun j => i.2.2 (visit sg j))
    (fun _ => 0) j

lemma loc (sg : Bool) :
    (t.scene.layout sg).Local t.fmt.layout (t.slack sg) := by
  intro x i j h
  refine ⟨fun e => congrArg t.endpoint (h.1 e), fun e => congrArg t.endpoint (h.2.1 e), ?_⟩
  intro l e
  by_cases a : l ∈ Set.range t.double
  · obtain ⟨v,rfl⟩ := a
    erw [t.pick, t.pick]
    apply h.2.2
    have sq : visit sg (visit sg v) = v := by cases sg <;> simp [visit]
    simpa only [scene, site, sq] using e
  · simp only [slack, Function.extend_apply' _ _ _ a]

end Form

variable {t : Form}

def box (s : Memory t) : Box t.fmt where
  a := s.e
  i := s.c
  h := s.f
  active := s.e_pos
  inactive := s.c_pos
  spin := s.f_pos
  size := s.size.trans (add_le_add (t.bits_pair.trans t.base_floor) le_rfl)
  saving := s.saving.trans (by gcongr; linarith [t.bits_pair, t.logd, t.n_lo])

lemma idle (s : Memory t) : block s (fun _ => 1) = 1 := by
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases h : x = y <;> simp [block, Matrix.one_apply, h]

lemma pipe {S E E' : Type} [Fintype S] [DecidableEq S] (g : E' → E)
    (L : Matrix S E ℂ) (R : Matrix E S ℂ)
    (A : Fin t.k → Matrix S S ℂ) (B : Fin t.fmt.n → Matrix S S ℂ)
    (h : ∀ j, B (t.double j) = A j)
    (pad : ∀ j ∉ Set.range t.double, B j = 1) (x y : E') :
    (foldOut B (R.submatrix g id) * L.submatrix id g) y x =
      (foldOut A R * L) (g y) (g x) := by
  rw [foldOut_list, foldOut_list, prod_pad t.mono B pad, show B ∘ t.double = A from funext h]
  rfl

theorem prices {sg : Bool} {Z : t.In → ℂ} (h : Model t sg Z) :
    Z ∈ packet (t.scene.layout sg) (t.scene.N ^ 3)
      (t.scene.target - 1 / t.scene.N ^ 11) := by
  obtain ⟨s,L,R,B,E,hE,h⟩ := h
  let g := Function.invFun t.endpoint
  let B' := Function.extend t.double B (fun _ _ _ => 1)
  let E' := Function.extend t.double E (fun _ _ => 0)
  let Z' := chain (f := t.fmt) (L.submatrix id g) (R.submatrix g id)
    (fun j z => block s (B' j z) + E' j z)
  have clone : Z = Z' ∘ t.slack sg := by
    symm
    funext i
    unfold Z'
    rw [h, Function.comp_apply, chain_product]
    have pin (j) : g (t.endpoint j) = j :=
      Function.leftInverse_invFun t.endpoint.injective _
    simp only []
    apply (pipe (t := t) _ _ _
      (fun j => block s (B j (i.2.2 (visit sg j))) + E j (i.2.2 (visit sg j))) _ ?_ ?_ _ _).trans
    · simp only [Form.slack, pin]
    · simp only [B', E', t.mono.injective.extend_apply, t.pick, implies_true]
    · intro j hj
      simp only [B', E', Function.extend_apply' _ _ _ hj, idle, add_zero]
  rw [clone]
  apply packet_pull (t.loc sg)
  apply packet_mono le_rfl (((box s).bill_le s.size s.saving).trans t.coupon)
  apply Box.chain_packet (b := box s) t.fmt_big _ _ B' E'
  intro j z
  change ((E' j z).rank : ℝ) ≤ (s.e : ℝ) * s.c * s.f / t.u ^ 500
  by_cases a : j ∈ Set.range t.double
  · obtain ⟨j,rfl⟩ := a
    simp only [E', t.mono.injective.extend_apply]
    exact hE _ _
  · simp only [E', Function.extend_apply' _ _ _ a, Matrix.rank_zero, Nat.cast_zero]
    positivity

end OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Shape
