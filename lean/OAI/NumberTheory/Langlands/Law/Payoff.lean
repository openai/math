module

public import OAI.NumberTheory.Langlands.Law.Ladder
public import OAI.NumberTheory.Langlands.Law.Empirical
import OAI.NumberTheory.Langlands.Law.VertexSketch
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Uniform empirical control of cost functions by no-ladders -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open scoped Ac Topology
open bip Filter

variable {A : Ac.{0}} [Abel A] [Measured A] [Tensor A]
  {ι : Type} [Fintype ι]

namespace Fmt

open CategoryTheory.Langlands

omit [Tensor A] [Fintype ι] in
def size (p : Fmt A ι) : ℝ := len A p.src + len A p.tgt

theorem value_nn (p q : Fmt A ι) : 0 ≤ p.value q := (len A).rk_nonneg _

theorem value_le [TensorMeasured A] (p q : Fmt A ι) :
    p.value q ≤ p.size * q.size := by
  calc
    _ ≤ len A (p.src ⊗ₒ q.src) := (len A).rk_le_src _
    _ ≤ _ := by
      rw [len_tObj, size, size]
      exact mul_le_mul
        (le_add_of_nonneg_right ((len A).nonneg _))
        (le_add_of_nonneg_right ((len A).nonneg _))
        ((len A).nonneg _)
        (add_nonneg ((len A).nonneg _) ((len A).nonneg _))

theorem pad [AllLengths A] (p : Fmt A ι) (M : ℝ) (h : 0 < M) (hp : p.size ≤ M) :
    ∃ x : Probe A ι, len A x.obj = M ∧ ∀ q : Fmt A ι,
      x.fmt.value q = p.value q ∧ q.value x.fmt = q.value p := by
  obtain ⟨Z,hz⟩ := AllLengths.exists_len (C := A) (M - p.size) (by linarith)
  let X := bip p.src (bip p.tgt Z)
  have hX : len A X = M := by unfold X; rw [Length.bip, Length.bip, hz]; unfold size; ring
  let g (l : ι) : Mor X X := fst ≫ₐ p.arr l ≫ₐ inl ≫ₐ inr
  refine ⟨⟨X, hX.symm ▸ h, g⟩, hX, fun q => ?_⟩
  have hi : (inl : Mor p.src X) ≫ₐ fst = aid _ := by simp
  have hj : ((inl ≫ₐ inr) : Mor p.tgt X) ≫ₐ (snd ≫ₐ fst) = aid _ := by simp
  exact ⟨(len A).respectsSplit.pair_minor (tensorBi A) p.arr q hi hj g (fun _ => rfl),
    (len A).respectsSplit.pair_minor (tensorBi A).flip p.arr q hi hj g (fun _ => rfl)⟩

end Fmt

variable [AllLengths A] [TensorMeasured A] [QLinear A] [LadderAPI] {B : ℕ}

theorem no_ladder_fmt (seed : SeedAt A B) (M : ℝ) (hM : 0 < M)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ x y : Fin n → Fmt A ι,
      (∀ i, (x i).size ≤ M) → (∀ j, (y j).size ≤ M) →
      ¬ IsLadder δ (fun i j => (x i).value (y j)) := by
  obtain ⟨n,hn⟩ := LadderAPI.bound B ι (show 0 < δ/(M*M) by positivity)
  refine ⟨n,fun x y hx hy e => ?_⟩
  choose p plen hp using fun i => (x i).pad _ hM (hx i)
  choose q qlen hq using fun j => (y j).pad _ hM (hy j)
  apply hn seed p q
  intro i j k hij hjk
  simp only [Probe.value, plen, qlen, (hp _ _).1, (hq _ _).2, ← add_div]
  exact div_le_div_of_nonneg_right (e _ _ _ hij hjk) (by positivity)

variable {I : Type*} (x : I → Fmt A ι) (f : Fmt A ι → ℝ)

def signal (m σ : ℝ) : Signal I where
  X := {q : Fmt A ι // q.size ≤ m}
  row i q := σ * (x i).value q.val
  goal q := σ * f q.val

theorem regular_signal (U : Filter I) [U.NeBot] (seed : SeedAt A B)
    (h : ∀ q, Tendsto (fun i => (x i).value q) U (𝓝 (f q)))
    {c} (hx : ∀ᶠ i in U, (x i).size ≤ c)
    (m σ : ℝ) (hs : σ = 1 ∨ σ = -1) :
    (signal x f m σ).Regular U := by
  let M := max (max m c) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have hx' : ∀ᶠ i in U, (x i).size ≤ M :=
    hx.mono fun _ hi => hi.trans ((le_max_right ..).trans (le_max_left ..))
  have hm : m ≤ M := (le_max_left ..).trans (le_max_left ..)
  refine ⟨fun q => tendsto_const_nhds.mul (h q.val), ⟨M*M,by positivity,?_⟩, ?_⟩
  · filter_upwards [hx'] with i hi
    rintro ⟨q,hq⟩
    change σ * (x i).value q - σ * f q ≤ _
    have bound (j) (hj : (x j).size ≤ M) :
        (x j).value q ∈ Set.Icc 0 (M*M) :=
      ⟨Fmt.value_nn .., (Fmt.value_le ..).trans (mul_le_mul hj (hq.trans hm)
        (add_nonneg ((len A).nonneg _) ((len A).nonneg _)) hM.le)⟩
    obtain ⟨h0,h1⟩ := bound i hi
    have hf : f q ∈ Set.Icc 0 (M*M) :=
      isClosed_Icc.mem_of_tendsto (h q) (hx'.mono bound)
    obtain ⟨h2,h3⟩ := hf
    rcases hs with rfl|rfl <;> linarith only [h0,h1,h2,h3]
  · intro δ hδ
    obtain ⟨n,hn⟩ := no_ladder_fmt (ι := ι) seed M hM δ hδ
    refine ⟨_,hx',n,?_⟩
    intro v hv y bad good
    change Fin n → {q : Fmt A ι // q.size ≤ m} at y
    let q j := (y j).val
    have hgap (i j k) (hij : i < j) (hjk : j < k) :
        σ * (x (v k)).value (q j) + δ ≤ σ * (x (v i)).value (q j) := by
      have hi : 2*δ < σ * (x (v i)).value (q j) - σ * f (q j) := bad _ _ hij
      have hk : σ * (x (v k)).value (q j) - σ * f (q j) ≤ δ := good _ _ hjk
      linarith
    have hq j : (q j).size ≤ M := (y j).property.trans hm
    rcases hs with rfl|rfl
    · apply hn (fun i => x (v i.rev)) (fun j => q j.rev) (fun _ => hv _) (fun _ => hq _)
      intro i j k hij hjk
      simpa using hgap k.rev j.rev i.rev (by simpa) (by simpa)
    · apply hn (fun i => x (v i)) q hv hq
      intro i j k hij hjk
      linarith only [hgap i j k hij hjk]

end OAI.NumberTheory.Langlands.Law

