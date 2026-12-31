module
public import OAI.NumberTheory.Langlands.LatticeModifications.CirrusSnow
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Lens
import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Anchor

import Mathlib.Topology.Separation.Profinite

/-!
# Sale transfers

From a sellable sampler in the larger algebra, we obtain the sampler
economic criterion in the original algebra (selling dispatches). Sticker
functions are preserved by shadowing with countably many observations,
so the flash test, which needs to work for all sticker profiles, still
passes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Set Filter Topology MulOpposite Sampling

variable {J D X : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
variable {P Q : Plaques J D}

namespace Campaign
open Wall

private theorem record (h : P.Overcast Q) {I : Type} [Countable I]
    (f : I → P.Stone → ℝ) (cont : ∀ i, Continuous (f i)) :
    ∃ T : P.Probes, ∀ {x y}, Plaques.Shadows T x y →
      ∀ i, f i x = f i (h.rain y) := by
  let B := {b : I × ℚ × ℚ // (b.2.1 : ℝ) < b.2.2}
  choose C cl left right using fun b : B => exists_clopen_of_closed_subset_open
    (isClosed_Iic.preimage (cont b.1.1)) (isOpen_Iio.preimage (cont b.1.1))
    (preimage_mono (Iic_subset_Iio.mpr b.2))
  let s b := P.diagram ⁻¹' C b
  have m b : s b ∈ P.large := P.diagram_preimage_mem (cl b)
  refine ⟨⟨range s,countable_range _,range_subset_iff.mpr m⟩, ?_⟩
  intro x y sh i
  have agree b : x ∈ C b ↔ h.rain y ∈ C b := by
    rw [← P.extend_preimage_diagram (cl b), h.rain_mem (m b)]
    simpa using sh (s b) (mem_range_self _) 1
  have cmp (x z) (hx : ∀ b, x ∈ C b → z ∈ C b) : f i z ≤ f i x := by
    by_contra! lt
    obtain ⟨q,qx,qz⟩ := exists_rat_btwn lt
    obtain ⟨r,qr,rz⟩ := exists_rat_btwn qz
    let b : B := ⟨⟨i,q,r⟩,qr⟩
    exact rz.asymm (right b (hx b (left b qx.le)))
  exact le_antisymm (cmp _ _ (fun b => (agree b).mpr)) (cmp _ _ (fun b => (agree b).mp))

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}

private lemma strings_net (C : Scene S F) (d : ℝ) :
    ∃ N : Set C.Strings, N.Countable ∧ ∀ x, ∃ z ∈ N, z ∈ C.ball x d := by
  choose l hl using fun (x : C.Strings) i j => Coset.anchor_dense ((x i).lat j) d
  choose a ha using fun (x : C.Strings) i j => Coset.anchor_dense ((x i).aux j) d
  let f x := (l x, a x)
  choose z hz using fun t : range f => t.property
  refine ⟨range z, countable_range _, fun x => ?_⟩
  let t : range f := ⟨_,mem_range_self x⟩
  have le : l (z t) = l x := congrArg Prod.fst (hz t)
  have ae : a (z t) = a x := congrArg Prod.snd (hz t)
  refine ⟨z t, mem_range_self _, fun i => ⟨fun j => ?_,fun j => ?_⟩⟩
  · have h := hl (z t) i j
    rw [le] at h
    exact (hl x i j).trans h.symm
  · have h := ha (z t) i j
    rw [ae] at h
    exact (ha x i j).trans h.symm

variable [IsTopologicalGroup J] [TopologicalSpace.SeparableSpace J] [SMul J C.Strings]

/-- Transfer from Q economic tests to P. The sticker flash hypothesis
(same stickers read upstairs under the Stone projection) and the
sellable sampler are in the larger algebra; we output a sampler in
the original algebra passing the flash with the original stickers.
It sells dispatches under any canvas (so does not itself claim to have
finite patrols). -/
theorem sells_under (h : P.Overcast Q) (v : Subgroup J → ℝ)
    (hv : ∀ K, 0 ≤ v K)
    {f g : Sticker P C.Strings} {c d : ℝ}
    {Y : Booth Q C.Strings} {V : ℝ → Prop} {n : ℕ} {ω : ℝ} {L : Lens C}
    (hf : f.Regular C.ball c) (hg : g.Regular C.ball d)
    (ball : Y.ball = C.ball)
    (sell : Y.Sellable V (PlaqueRoot.fee v) n ω)
    (flash : L.Flashes Y (f ∘ h.rain) (g ∘ h.rain) 1) :
    ∃ B : Booth P C.Strings, B.ball = C.ball ∧ L.Flashes B f g 1 ∧
      ∀ {E : Type} (p : Port P C.Strings E) {area ok good},
        p.booth = B → p.depth = V →
        (∀ b, ok b → p.honest b) →
        (∀ c, Canvas p.booth p.bounded (PlaqueRoot.fee v) area ok good c) →
        p.Sells area n ω := by
  obtain ⟨N,small,cover⟩ := strings_net C (max c d)
  let price : N ⊕ N → P.Stone → ℝ := Sum.elim (fun x a => f a x) (fun x a => g a x)
  have cont i : Continuous (price i) := by
    cases i with
    | inl x => exact hf.printed x
    | inr x => exact hg.printed x
  have := small.to_subtype
  obtain ⟨T,same⟩ := record h price cont
  obtain ⟨y,sh,trade⟩ := Cirrus.hail h T hv sell
  refine ⟨Cirrus.mist Y y,ball,?_,trade⟩
  intro δ pos
  obtain ⟨ξ,xp,ν,np,shot⟩ := flash δ pos
  refine ⟨ξ,xp,ν,np, ?_⟩
  intro a W M wavy
  have ef : f a = f (h.rain (y a)) := by
    funext x
    obtain ⟨z,hz,p⟩ := cover x
    have e b := hf.plateau _ (le_max_left c d) b x z p
    rw [← e,← e]
    exact same (sh a) (.inl ⟨z,hz⟩)
  have eg : g a = g (h.rain (y a)) := by
    funext x
    obtain ⟨z,hz,p⟩ := cover x
    have e b := hg.plateau _ (le_max_right c d) b x z p
    rw [← e,← e]
    exact same (sh a) (.inr ⟨z,hz⟩)
  rw [ef,eg]
  exact shot (y a) W M wavy

end Campaign
end OAI.NumberTheory.Langlands.LatticeModifications
