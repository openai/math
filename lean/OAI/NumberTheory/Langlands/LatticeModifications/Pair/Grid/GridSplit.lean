module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.CategoryTheory.Langlands.ExactChainBasic

/-!
# Pointwise exact chains split into triangles

P4 `pair:descent`.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid

open CategoryTheory.Langlands

open scoped Ac

variable {s : GridShape} {C : TriCat.{0}} {E : Ac.{0}} [Abel E]
variable {G : Grid s C E} {X Y Z W : C.ac} {f : Mor X Y} {g : Mor Y Z}

private lemma mono_step {D : Ac} [Abel D] {U V W T : D} {i : Mor U V} {p : Mor V W}
    {f : Mor V T} (h : ShortExactA i p) (e : ExactA i f)
    (g : Mor W T) (hg : p ≫ₐ g = f) :
    g.Monic := by
  rw [Mor.monic_iff_ker]
  apply h.epic.pull_injective
  rw [Mor.pull_bot, ← Mor.ker_seq, hg, ← e.range, h.exact.range]

lemma Good.mono_next (h : G.Good) (hf : G.Mono f) (hz : G.Pos Z)
    (e : ∀ i, ExactA ((G.eval i).map f) ((G.eval i).map g)) :
    ∃ W, ∃ p : Mor Y W, ∃ k : Mor W Z,
      C.tri f.untri p.untri ∧ G.Epi p ∧ G.Mono k ∧ p ≫ₐ k = g := by
  obtain ⟨W, p, t, hp⟩ := h.quotient hf
  have ses := h.short t hf.source hp.target
  obtain ⟨k, hk⟩ := h.descend hp hz g fun i ↦ by rw [← (e i).range, (ses i).exact.range]
  exact ⟨W, p, k, t, hp, ⟨hp.target, hz, fun i ↦ mono_step (ses i) (e i) _
    (by rw [← AF.map_seq, hk])⟩, hk⟩

private structure Front (G : Grid s C E) {X Y : C.ac} (f : Mor X Y) where
  Z : C.ac
  k : Mor Z X
  mono : G.Mono k
  exact (i : s.Label) : ExactA ((G.eval i).map k) ((G.eval i).map f)

variable {A : ℕ → C.ac} {d : ∀ i, Mor (A i) (A (i + 1))}

public theorem Good.split (h : G.Good) (hA : ∀ i, G.Pos (A i)) (hd : G.Pointwise d) :
    ∃ Z : ℕ → C.ac, ∃ k : ∀ n, Mor (Z n) (A n), ∃ p : ∀ n, Mor (A n) (Z (n + 1)),
      IsZeroA (Z 0) ∧ (∀ n, G.Pos (Z n)) ∧
      (∀ n, C.tri (k n).untri (p n).untri) ∧
      (∀ n, p n ≫ₐ k (n + 1) = d n) := by
  let start : Front G (d 0) :=
    { Z := 0
      k := 0
      mono := ⟨h.zero, hA 0, fun i ↦ Mor.monic_iff.mpr fun x _ ↦
        ((G.eval i).map_isZero (.zero _)).all_eq_zero x⟩
      exact := fun i ↦ ExactA.iff_range.mpr (by
        rw [(hd i).monic.ker, AF.map_zero, Mor.range_zero]) }
  have step (n : ℕ) (u : Front G (d n)) :
      ∃ v : Front G (d (n + 1)), ∃ p : Mor (A n) v.Z,
        C.tri u.k.untri p.untri ∧ p ≫ₐ v.k = d n := by
    obtain ⟨Z, p, k, t, hp, hk, e⟩ := h.mono_next u.mono (hA _) u.exact
    refine ⟨⟨Z, k, hk, fun i ↦ ?_⟩, p, t, e⟩
    rw [← ExactA.epi_seq (hp.epic i), ← AF.map_seq, e]
    exact (hd i).exact n
  let v : ∀ n, Front G (d n) := Nat.rec start (fun n u ↦ (step n u).choose)
  exact ⟨fun n ↦ (v n).Z, fun n ↦ (v n).k, fun n ↦ (step n (v n)).choose_spec.choose,
    IsZeroA.zero C.ac, fun n ↦ (v n).mono.source,
    fun n ↦ (step n (v n)).choose_spec.choose_spec.1,
    fun n ↦ (step n (v n)).choose_spec.choose_spec.2⟩

public theorem Good.split_exact {D : Ac} [Abel D] (h : G.Good)
    (hA : ∀ i, G.Pos (A i)) (hd : G.Pointwise d)
    (F : AF C.ac D)
    (hf : ∀ {X Y Z : C.ac} {f : Mor X Y} {g : Mor Y Z},
      C.tri f.untri g.untri → G.Pos X → G.Pos Z → ShortExactA (F.map f) (F.map g)) :
    ExactChain (fun n ↦ F.map (d n)) := by
  obtain ⟨Z, k, p, hz, hZ, t, e⟩ := h.split hA hd
  refine ExactChain.of_short (f := fun n => F.map (k n)) (g := fun n => F.map (p n))
    (F.map_isZero hz) (fun n ↦ hf (t n) (hZ _) (hZ _)) ?_
  intro n
  rw [← F.map_seq, e]

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid
