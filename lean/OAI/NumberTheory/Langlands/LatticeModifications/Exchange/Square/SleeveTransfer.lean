module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Square.Brush

/-!
# Comparing meromorphic frames through a square
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Square

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

variable {x y : Step n E} {γ α : Tag p K}
  {X Y Z Y' : Coset n E (WittVector p (unitBall K)) (Witt.Frame p K)}

open Step

variable {f g u v f' g' u' v' : Gauge n E (MF p K)}
  {d d' : Square n E (WB p K)}
  {P : x.Edge γ.mer} {Q : y.Edge α.mer}

local notation "G" => Gauge.map (MF.ofWB (p := p))

lemma Sleeve.merValid (h : d.Sleeve x y γ.merZ α.merZ f g u v) :
    d.Valid x y γ.mer α.mer := h.valid MF.ofWB_injective rfl rfl

lemma transfer (hr : PairReg γ.mer α.mer)
    (h : d.Sleeve x y γ.merZ α.merZ f g u v)
    (h' : d'.Sleeve x y γ.merZ α.merZ f' g' u' v')
    (hx : Changes P f f') (hy : Changes Q g g') :
    ∃ U V, d'.Coheres d P Q U V ∧ Changes U u u' ∧ Changes V v v' := by
  have hf : P.dst * d'.g = d.g * Q.src := by
    apply Gauge.map_injective MF.ofWB_injective
    apply mul_left_cancel (a := f * x.diag γ.merZ)
    rw [map_mul,map_mul,← mul_assoc,hx.dst,← mul_assoc _ (G d.g)]
    exact h'.g.trans (by rw [show _ * G d.g = _ from h.g,hy.eqn])
  obtain ⟨U,V,hc⟩ := exists_coheres hr h'.merValid h.merValid hf
  have hu : Changes U u u' := by
    rw [Changes, ← h.a, ← h'.a]
    change f * G d.a * _ = f' * G d'.a

    rw [mul_assoc, ← map_mul, ← hc.a, map_mul, ← mul_assoc, hx.eqn]
  refine ⟨_,_,hc,hu,?_⟩
  rw [Changes, ← h.b, ← h'.b]
  change _ * G d.b * _ = _ * G d'.b
  rw [mul_assoc, ← map_mul, ← hc.b, map_mul, ← mul_assoc, hu.dst]

lemma Sleeve.toMer {f g u v : Gauge n E R} {d : Square n E A}
    (h : d.Sleeve x y γ.z α.z f g u v) :
    (d.map WB.of).Sleeve x y γ.merZ α.merZ
      (Gauge.map MF.of f) (Gauge.map MF.of g) (Gauge.map MF.of u) (Gauge.map MF.of v) := by
  have key (z : Gauge n E A) :
      Gauge.map MF.of (Gauge.map (algebraMap A R) z) =
      Gauge.map (algebraMap B M) (Gauge.map WB.of z) := by
    ext; exact MF.of_algebraMap _
  constructor
  · rw [← h.g,map_mul,map_mul,Step.map_diag,Tag.of_z,key]; rfl
  · rw [← h.a,map_mul,key]; rfl
  · rw [← h.b,map_mul,map_mul,Step.map_diag,Tag.of_z,key]; rfl
  · simpa only [map_mul,key,Step.map_diag,Tag.of_z] using! congrArg (Gauge.map MF.of) h.c

private lemma swap_map (d : Square n E A) :
    (d.map WB.of).swap = d.swap.map WB.of := by
  simp [map,swap]

variable [CompleteSpace K] {L : ℝ}
  {π : MerPin x γ α L} {ρ : MerPin y α γ L}

lemma transfer_wrap (hr : PairReg γ.mer α.mer)
    (h : d.Sleeve x y γ.merZ α.merZ f g u v)
    (hc : d.Centered y π) (hc' : d.swap.Centered x ρ)
    {d₀ : Square n E A} (hw : d₀.Wraps x y γ α X Y Z Y')
    (hf : x.Renders γ f X Y) (hg : y.Renders α g Y Z) :
    y.Renders α u X Y' ∧ x.Renders γ v Y' Z ∧
      y.voltage α u = y.voltage α g + d₀.offset x y γ α ∧
      x.voltage γ v = x.voltage γ f - d₀.swap.offset y x α γ := by
  obtain ⟨f₀,g₀,u₀,v₀,h₀⟩ := hw.frames
  obtain ⟨P,hP⟩ := (renders_of x γ f₀).changes
    (show x.Renders γ f .. from by rw [h₀.fsrc,h₀.fdst]; exact hf)
  obtain ⟨Q,hQ⟩ := (renders_of y α g₀).changes
    (show y.Renders α g .. from by rw [h₀.gsrc,h₀.gdst]; exact hg)
  obtain ⟨U,V,he,hU,hV⟩ := transfer hr h₀.sleeve.toMer h hP hQ
  refine ⟨?_,?_,?_,?_⟩
  · rw [← h₀.usrc, ← h₀.udst]
    exact hU.renders (renders_of ..)
  · rw [← h₀.vsrc, ← h₀.vdst]
    exact hV.renders (renders_of ..)
  · rw [(hU.adapts (Gauge.pole_mf_of _)).voltage,(hQ.adapts (Gauge.pole_mf_of _)).voltage]
    exact he.pitch_offset hr.snd h.merValid hw.valid hc
  · rw [(hV.adapts (Gauge.pole_mf_of _)).voltage,(hP.adapts (Gauge.pole_mf_of _)).voltage]
    have he' := he.swap
    rw [swap_map] at he'
    rw [he'.pitch_offset hr.fst h.merValid.swap hw.valid.swap hc', add_sub_cancel_right]

lemma transfer_twin (hr : PairReg γ.mer α.mer)
    (h : d.Sleeve x y γ.merZ α.merZ f g u v)
    (hc : d.Centered y π) (hs : d.swap.Centered x ρ)
    (h' : d'.Sleeve x y γ.merZ α.merZ f' g' u' v')
    (hc' : d'.Centered y π) (hs' : d'.swap.Centered x ρ)
    {b : ℝ} (hx : x.Twin γ f f' b) (hy : y.Twin α g g' b) :
    y.Twin α u u' b ∧ x.Twin γ v v' b :=
  let ⟨_,hP,hx'⟩ := twin_iff.mp hx
  let ⟨_,hQ,hy'⟩ := twin_iff.mp hy
  let ⟨_,_,he,hU,hV⟩ := transfer hr h h' hP hQ
  ⟨twin_iff.mpr ⟨_,hU,(he.thin_iff hr.snd h'.merValid h.merValid hc' hc _).mpr hy'⟩,
    twin_iff.mpr ⟨_,hV,(he.swap.thin_iff hr.fst h'.merValid.swap h.merValid.swap
      hs' hs _).mp hx'⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Square
