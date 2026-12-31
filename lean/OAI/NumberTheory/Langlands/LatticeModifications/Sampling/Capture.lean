module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Drift
public import Mathlib.Tactic.Linarith

/-!
# Transfer of infima via compact traps
Part of P4 Proposition force:limit. For the hard direction, use a common
slice with the following compact capture property: a bound above a continuous
barrier can be checked, up to any tolerance, on a compact set of classical
points (up to the given error).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Set Filter Topology

variable {T : Type*} [TopologicalSpace T]

/-- For any admissible pullback `w`, to secure the lower bound `a + V` on the
set `S`, it suffices to check `b + V` for `b > a` on a certain compact subset. -/
def Capture (W : (T → ℝ) → Prop) (S : Set T) (V : T → ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ∃ C ⊆ S, IsCompact C ∧ ∀ w, W w →
    (∀ t ∈ C, b + V t ≤ w t) → ∀ t ∈ S, a + V t ≤ w t

variable {I X : Type*} {Y : I → Type*}

/-- Statement that limiting ball infima are exact in the limit. -/
structure InfTracks (U : UFrame I) (v : X → EReal) (V : X → ℝ)
    (B : Set X) (u V' : ∀ i, Y i → ℝ) (B' : ∀ i, Set (Y i)) : Prop where
  bound {a b : ℝ} : a < b → (∀ x ∈ B, ↑(b + V x) ≤ v x) →
    ∀ᶠ i in U.f, ∀ y ∈ B' i, a + V' i y ≤ u i y
  witness {a : ℝ} {x} : x ∈ B → v x < ↑(a + V x) →
    ∀ᶠ i in U.f, ∃ y ∈ B' i, u i y < a + V' i y

namespace Drift

/-- The test function is determined on the anchor box to arbitrary precision
by sufficiently deep match. -/
def Traces {U : UFrame I} (D : Drift U X Y) (B : Set X)
    (V : X → ℝ) (V' : ∀ i, Y i → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d, ∀ᶠ i in U.f,
    ∀ x ∈ B, ∀ y : Y i, D.near d x y → |V' i y - V x| ≤ ε

/-- The ball comparison. Every near-enough point still belongs to the
corresponding ball eventually. -/
def Persists {U : UFrame I} (D : Drift U X Y) (B : Set X) (B' : ∀ i, Set (Y i)) : Prop :=
  ∀ x ∈ B, ∃ d, ∀ᶠ i in U.f, ∀ y : Y i, D.near d x y → y ∈ B' i

variable {U : UFrame I} {D : Drift U X Y} {B : Set X} {V : X → ℝ}
  {u V' : ∀ i, Y i → ℝ} {B' : ∀ i, Set (Y i)}

/-- The easier direction requires only persistence and tracing. -/
theorem Persists.witness (hp : D.Persists B B') (ht : D.Traces B V V')
    {a : ℝ} {x} (hx : x ∈ B) (hl : D.low u x < ↑(a + V x)) :
    ∀ᶠ i in U.f, ∃ y ∈ B' i, u i y < a + V' i y := by
  obtain ⟨b,hb,hb'⟩ := EReal.exists_between_coe_real hl
  obtain ⟨d,hd⟩ := hp x hx
  obtain ⟨e,he⟩ := ht _ (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hb'))
  filter_upwards [hd,he,Drift.witness hb (max d e)] with i hi hj hy
  obtain ⟨y,hy,hy'⟩ := hy
  refine ⟨y,hi y (D.mono (le_max_left ..) hy),?_⟩
  linarith [(abs_le.mp (hj x hx y (D.mono (le_max_right ..) hy))).1]

variable {S : Set T} {f : T → X} {W : (T → ℝ) → Prop}

/-- Uniform ability to lift the slice arbitrarily close to itself and hitting
any witness in the ballot region. -/
def Sweeps (D : Drift U X Y) (B' : ∀ i, Set (Y i)) (u : ∀ i, Y i → ℝ)
    (S : Set T) (f : T → X) (W : (T → ℝ) → Prop) : Prop :=
  ∀ d, ∀ᶠ i in U.f, ∀ y ∈ B' i,
    ∃ g : T → Y i, y ∈ g '' S ∧ (∀ t ∈ S, D.near d (f t) (g t)) ∧ W (u i ∘ g)

/-- Transfer ball infima. -/
theorem Sweeps.infTracks (hs : D.Sweeps B' u S f W) (hf : D.Stable f)
    (hm : MapsTo f S B) (hp : D.Persists B B') (ht : D.Traces B V V')
    (hv : ContinuousOn (V ∘ f) S) (hc : Capture W S (V ∘ f)) :
    InfTracks U (D.low u) V B u V' B' where
  witness hx hl := hp.witness ht hx hl
  bound {a b} hab h := by
    obtain ⟨a',haa',ha'b⟩ := exists_between hab
    obtain ⟨b',ha'b',hb'b⟩ := exists_between ha'b
    obtain ⟨C,hcs,hck,hcw⟩ := hc _ _ ha'b'
    obtain ⟨e,he⟩ := ht _ (sub_pos.mpr haa')
    obtain ⟨ε,hε,d,hd⟩ := hf.low_compact (u:=u) hck (fun t => b' + V (f t))
      (continuousOn_const.add (hv.mono hcs)).upperSemicontinuousOn
      (fun t htc => lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by gcongr)) (h _ (hm (hcs htc))))
    filter_upwards [he,hd,hs (max d e)] with i hei hdi hsi y hy
    obtain ⟨g,⟨t,hts,rfl⟩,hg,hgw⟩ := hsi y hy
    refine le_trans ?_ (hcw (u i ∘ g) hgw ?_ t hts)
    · dsimp
      linarith [(abs_le.mp (hei _ (hm hts) _ (D.mono (le_max_right ..) (hg t hts)))).2]
    · exact fun s hsc => le_trans (le_add_of_nonneg_right hε.le)
        (hdi _ hsc _ (D.mono (le_max_left ..) (hg s (hcs hsc))))

end Drift

namespace Capture

/-- Compact capture on sets in the classical domain via a basis in a larger spectrum.
It suffices to know compact capture for constants on the classical parts of arbitrarily
small relative neighborhoods, since we test against continuous functions. -/
theorem of_basis {P : Type*} [TopologicalSpace P] {S : Set P} (hk : IsCompact S)
    (pt : T → P) {W : (T → ℝ) → Prop} {V : P → ℝ} (hv : ContinuousOn V S)
    (base : ∀ x ∈ S, ∀ U ∈ 𝓝[S] x, ∃ K ∈ 𝓝[S] x, K ⊆ U ∧
      Capture W (pt ⁻¹' K) 0) :
    Capture W (pt ⁻¹' S) (V ∘ pt) := by
  intro a b hab
  obtain ⟨c,hac,hcb⟩ := exists_between hab
  obtain ⟨d,hcd,hdb⟩ := exists_between hcb
  refine hk.induction_on (p := fun A =>
      ∃ C ⊆ pt ⁻¹' S, IsCompact C ∧ ∀ w : T → ℝ, W w →
      (∀ t ∈ C, b + V (pt t) ≤ w t) → ∀ t ∈ pt ⁻¹' A, a + V (pt t) ≤ w t) ?_ ?_ ?_ ?_
  · exact ⟨∅,empty_subset _,isCompact_empty,fun _ _ _ _ ht => ht.elim⟩
  · rintro _ _ h ⟨C,hc,hk,hc'⟩
    exact ⟨C,hc,hk,fun _ hw hl _ ht => hc' _ hw hl _ (h ht)⟩
  · rintro _ _ ⟨C,hc,hkc,hc'⟩ ⟨D,hd,hkd,hd'⟩
    refine ⟨C ∪ D,union_subset hc hd,hkc.union hkd,?_⟩
    rintro w hw hl t (h|h)
    · exact hc' w hw (fun _ hs => hl _ (.inl hs)) t h
    · exact hd' w hw (fun _ hs => hl _ (.inr hs)) t h
  · intro x hx
    obtain ⟨K,hkn,hku,hcap⟩ := base x hx _
      (inter_mem self_mem_nhdsWithin ((hv x hx).preimage_mem_nhdsWithin
        (Ioo_mem_nhds (show d + V x - b < V x by linarith) (show V x < c + V x - a by linarith))))
    obtain ⟨C,hc,hck,hc'⟩ := hcap (c + V x) (d + V x) (by linarith)
    refine ⟨K,hkn,C,fun _ ht => (hku (hc ht)).1,hck,?_⟩
    intro w hw hl t ht
    refine le_trans ?_ (hc' w hw ?_ t ht)
    · rw [Pi.zero_apply,add_zero]
      linarith [(hku ht).2.2]
    · intro s hs
      rw [Pi.zero_apply,add_zero]
      linarith [(hku (hc hs)).2.1, hl s hs]

end Capture
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
