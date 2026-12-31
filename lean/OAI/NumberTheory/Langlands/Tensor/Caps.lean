module

public import OAI.NumberTheory.Langlands.Tensor.Pressure.Basic
public import OAI.NumberTheory.Langlands.Tensor.SheetAPI
import OAI.NumberTheory.Langlands.Tensor.Subbox

/-! # Finite caps cofinal for scalar pressure -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor

variable {X K : Type} [Field K] {p : Price X K} {τ : Tariff K}

set_option backward.isDefEq.respectTransparency.types false in
/-- A cofinal family of boxes recovers the total price. -/
theorem Price.SheetLaw.total_iSup {ι α} {β : ι → Type} (hp : p.SheetLaw τ)
    (s : SFormat X α) (v : α → K) (f : ∀ i, β i ↪ α)
    (hf : ∀ i, s.fmt.IsBox (Set.range (f i)))
    (hc : ∀ P : Finset α, ∃ i, ↑P ⊆ Set.range (f i)) :
    p.total s v = ⨆ i, p.total (s.pull (f i)) (fun k => v (f i k)) := by
  refine le_antisymm ?_ (iSup_le fun i => hp.box_le _ _ (f i) (hf i))
  refine iSup_le fun P => iSup_le fun hP => ?_
  let j := Function.Embedding.subtype (· ∈ P)
  obtain ⟨i, hi⟩ := hc P
  choose g hg using show ∀ k : P, ∃ y, f i y = k from fun k => hi k.2
  let h : P ↪ β i := ⟨g, fun k l e => Subtype.ext (by rw [← hg, ← hg, e])⟩
  have eq : (s.pull (f i)).pull h = s.pull j := by
    ext
    · simp only [SFormat.pull_fmt, Format.pull_eqAt, h, Function.Embedding.coeFn_mk, hg]
      rfl
    · simp only [SFormat.pull_score, h, Function.Embedding.coeFn_mk, hg]
      rfl
  have hb : (s.pull (f i)).fmt.IsBox (Set.range h) := by
    intro a ha
    have m : f i a ∈ P := by
      refine hP (f i a) fun x => ?_
      obtain ⟨_, ⟨k, rfl⟩, e⟩ := ha x
      exact ⟨_, (hg k).symm ▸ k.2, e⟩
    exact ⟨⟨_, m⟩, (f i).injective (hg _)⟩
  have H := hp.box_le _ (fun k => v (f i k)) h hb
  rw [eq, show (fun k => v (f i k)) ∘ h = fun (k : P) => v k from
    funext fun k => congrArg v (hg k), hp.finite] at H
  exact le_iSup_of_le i H


namespace Pressure

variable {ι : Type} [Fintype ι]
  (r : X) (x : ι → X) (σr : ℕ → ℝ) (σ : ι → ℕ → ℝ)

abbrev Cap (ι : Type) (n : ℕ) := Fin (n+1) × (ι → Fin (n+1))

def incl (n) : Cap ι n ↪ Index ι where
  toFun j := (j.1, fun i => j.2 i)
  inj' _ _ h := Prod.ext (Fin.ext (congrArg Prod.fst h))
    (funext fun i => Fin.ext (congrFun (congrArg Prod.snd h) i))

theorem incl_cofinal (P : Finset (Index ι)) : ∃ n, ↑P ⊆ Set.range (incl (ι := ι) n) := by
  let f (k : Index ι) := max k.1 (Finset.univ.sup k.2)
  refine ⟨P.sup f, fun k hk => ?_⟩
  have h : f k < P.sup f + 1 := Nat.lt_succ_iff.mpr (Finset.le_sup hk)
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp h
  exact ⟨(⟨k.1, h₁⟩, fun i =>
    ⟨k.2 i, lt_of_le_of_lt (Finset.le_sup (Finset.mem_univ _)) h₂⟩), rfl⟩

def capShape (n : ℕ) : SFormat X (Cap ι n) :=
  (.prod (.single r fun k => σr k) (.pi fun i => .single (x i) fun k => σ i k))

private theorem incl_box (n) :
    (capShape r x σr σ n).fmt.Subbox (shape r x σr σ).fmt (incl n) :=
  Format.Subbox.prod (.single _ Fin.val_injective)
    (.pi fun _ => .single _ Fin.val_injective)

theorem cap_score (n) (j) :
    (capShape r x σr σ n).score j = σr j.1 + ∑ i, σ i (j.2 i) :=
  shape_score r x σr σ (incl n j)

theorem cost_caps [SheetAPI] (hp : p.Law τ) :
    p.cost (sheet r x σr σ) =
      ⨆ n, p.total (capShape r x σr σ n) (fun j => entry (incl n j)) := by
  rw [sheet, hp.sheet.cost_mk, hp.sheet.total_iSup _ _ incl
    (fun n => (incl_box r x σr σ n).box) incl_cofinal]
  refine iSup_congr fun n => congrArg (fun s => p.total s _) ?_
  exact SFormat.ext (incl_box r x σr σ n).fmt (fun _ => rfl)

end Pressure
end OAI.NumberTheory.Langlands.Tensor
