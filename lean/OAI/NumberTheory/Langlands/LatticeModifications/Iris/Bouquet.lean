module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Hill.Fit
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Hill.Bundle
public import OAI.NumberTheory.Langlands.LatticeModificationsFan

/-!
# Assembling the label fans into a pad
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Hill

open Wall Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {h : Hill l}

abbrev Zone (K : Sub l) (Ω : Cell S) (ε η : ℝ) :=
  letI := (l.setting Unit).action
  (l.geometry.pi Unit).Fan K Ω.functionUnit ε η

namespace Nest

variable {n : Nest h}

lemma Good.touch_iff (hn : n.Good) (k : Key n.v) (t) (x) :
    n.touch k t x ↔
    ∃ j, act j (h.label x) ∈ k.label ∧ h.Sees (n.v.depot k.spot) t j x := by
  unfold Sees
  rw [←hn.crown.w]
  rfl

lemma Good.single (hn : n.Good) (p : Pad n.v) (hp : p.batch.Valid)
    {t} (ht : 0 < t) (x) (i j : p.I)
    (hi : n.touch (p.root i) t x) (hj : n.touch (p.root j) t x) : i = j :=
  Avenue.Batch.hit_unique hn.valid hp ht (x := h.strings x) (d := h.label x)
    (r := t) (s := t) hi hj

structure Bouquet (n : Nest h) where
  Ω : Cell S
  ε : ℝ
  η : n.v.Spot → ℝ
  zone : ∀ i : n.v.Spot, Zone (n.v.depot i).stab (Ω ⊓ n.mask) ε (η i)

namespace Bouquet

variable (b : n.Bouquet)

def pad : Pad n.v where
  I := letI := (l.setting Unit).action; Σ i, Fin (b.zone i).n
  root := fun ⟨i,j⟩ =>
    letI := (l.setting Unit).action
    ⟨i,(b.zone i).V j,(l.setting Unit).plaques.sub ((b.zone i).smallV j),(b.zone i).fixedV j⟩
  inner := fun ⟨i,j⟩ =>
    letI := (l.setting Unit).action
    ⟨i,(b.zone i).X j,(l.setting Unit).plaques.sub ((b.zone i).smallX j),(b.zone i).fixedX j⟩
  outer := fun ⟨i,j⟩ =>
    letI := (l.setting Unit).action
    ⟨i,(b.zone i).Y j,(l.setting Unit).plaques.sub ((b.zone i).smallY j),(b.zone i).fixedY j⟩

lemma valid : b.pad.batch.Valid where
  ok i := (b.pad.root i).ok
  apart := by
    rintro ⟨i,s⟩ ⟨j,t⟩ ne (e : i = j)
    subst j
    have h : s ≠ t := by intro e; subst t; exact ne rfl
    let := (l.setting Unit).action
    exact (b.zone i).apart h

lemma missed (i : n.v.Spot) :
    letI := (l.setting Unit).action
    b.pad.batch.missed i = (⋃ j, (b.zone i).V j)ᶜ := by
  ext x
  simp only [Avenue.Batch.missed, Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
  apply not_congr
  constructor
  · rintro ⟨⟨j,t⟩, (e : j = i), hx⟩
    subst j
    exact ⟨t,hx⟩
  · rintro ⟨t,hx⟩
    exact ⟨⟨i,t⟩, rfl,hx⟩

lemma loss (hn : n.Good) : b.pad.batch.loss n.g.μ ≤ ∑ i, b.η i := by
  apply Finset.sum_le_sum
  intro i _
  rw [b.missed,hn.crown.μ]
  let := (l.setting Unit).action
  exact (b.zone i).loss

lemma lower_upper (hn : n.Good) (j : b.pad.I) :
    n.land.area b.Ω - b.ε ≤ (b.pad.inner j).volume n.g ∧
    (b.pad.outer j).volume n.g ≤ n.land.area b.Ω + b.ε := by
  obtain ⟨i,t⟩ := j
  unfold Key.volume
  rw [hn.crown.μ, hn.crown.vol]
  have e := (b.Ω ⊓ n.mask).mass_functionUnit
  change _ = n.land.area b.Ω at e
  rw [← e]
  let := (l.setting Unit).action
  exact ⟨(b.zone i).lower t, (b.zone i).upper t⟩

variable [HaveLocale]

lemma outer (hn : n.Good) (j : b.pad.I)
    {t x y} (hx : n.touch (b.pad.root j) t x) (hh : n.land.hit b.Ω t (x,y)) :
    n.touch (b.pad.outer j) t y := by
  obtain ⟨i,s⟩ := j
  rw [hn.touch_iff] at hx ⊢
  obtain ⟨k,hv,hz⟩ := hx
  obtain ⟨hz',g,hg,e⟩ := Hit.follow (Ω := b.Ω ⊓ n.mask) hh hz
  refine ⟨k,?_,hz'⟩
  rw [← e]
  let := (l.setting Unit).action
  exact (b.zone i).outer (i := s) hv hg

lemma inner (hn : n.Good) (j : b.pad.I)
    {t x y} (hx : n.touch (b.pad.root j) t x) (hy : n.touch (b.pad.inner j) t y) :
    ∃ a v, n.land.hit b.Ω t (x,y.window (1,a,v)) := by
  obtain ⟨i,s⟩ := j
  rw [hn.touch_iff] at hx hy
  obtain ⟨_,hv,hx⟩ := hx
  obtain ⟨_,hw,hy⟩ := hy
  let := (l.setting Unit).action
  obtain ⟨g,hg,k,hk,blur⟩ := (b.zone i).inner (i := s) hv hw
  exact hit_adjust (Ω := b.Ω ⊓ n.mask) (g := g) hx hy hk hg blur

lemma fragrant (hn : n.Good) {δ} (hδ : n.B * ∑ i, b.η i ≤ δ) :
    n.Fragrant b.pad b.Ω δ b.ε where
  valid := b.valid
  loss := (mul_le_mul_of_nonneg_left (b.loss hn) hn.award.loss).trans hδ
  apart := hn.single _ b.valid
  near j := (b.lower_upper hn j).1
  far j := (b.lower_upper hn j).2
  outer i _ _ := fun h => b.outer hn i h
  inner i _ ht f g bad good := by
    have hw := hn.valid.native
    rw [hn.crown.w] at hw
    refine beats_adjust (b.Ω ⊓ n.mask) hw ht ?_
    intro x y e
    obtain ⟨hx,hy⟩ := bad _ _ e
    obtain ⟨a,v,hh⟩ := b.inner hn i hx hy
    exact ⟨a,v,hh,good _ _ _ hh⟩

end Bouquet
end Nest
variable (l)

structure Breeze (γ : ℝ) (f : Sub l → ℝ) : Prop where
  gamma : 0 < γ
  positive (K) : 0 < f K
  zones (K : Sub l)
    (hc : IsCompact (K : Set (Unit → l.J))) (ho : IsOpen (K : Set (Unit → l.J)))
    {δ : ℝ} (hd : 0 < δ) {Ω : Cell S} (hn : Narrow δ Ω) {ε : ℝ} (he : 0 < ε) :
    Nonempty (Zone K Ω ε (f K * δ^γ))

lemma breeze [HaveFans] : ∃ γ f, Breeze l γ f := by
  obtain ⟨γ,hg,h⟩ := HaveFans.fans l
  have aux (K : Sub l) : ∃ c > 0, IsCompact (K : Set (Unit → l.J)) →
      IsOpen (K : Set (Unit → l.J)) →
      ∀ δ : ℝ, 0 < δ → ∀ Ω : Cell S, Narrow δ Ω → ∀ ε : ℝ, 0 < ε →
        Nonempty (Zone K Ω ε (c * δ^γ)) := by
    by_cases hc : IsCompact (K : Set (Unit → l.J))
    · obtain ⟨c,hc',e⟩ := h K hc
      exact ⟨c,hc',fun _ ho δ hd Ω hn ε he => e δ hd Ω hn ε he K ho le_rfl⟩
    · exact ⟨1,one_pos,fun h => (hc h).elim⟩
  choose f hf hf' using aux
  exact ⟨γ,f,hg,hf,fun K hc ho _ hd _ hn _ he => hf' K hc ho _ hd _ hn _ he⟩

variable {l} [HaveLocale] {γ : ℝ} {f : Sub l → ℝ}

lemma Breeze.sunny {n : h.Nest} (b : Breeze l n.γ f) (hn : n.Good)
    (hr : 0 < n.r₀) (hC : load f n.v n.B ≤ n.C) {K} (hK : 2 ≤ n.κ*K) :
    n.land.Sunny K where
  K_pos := (mul_pos_iff_of_pos_left hn.award.slope).mp (lt_of_lt_of_le zero_lt_two hK)
  dim_pos := hn.crown.shape
  factor_pos := hn.factor
  gross_nn := hn.gross
  area_nn _ := MeasureTheory.measureReal_nonneg
  area_add := area_clip _
  hit_bot t z := by
    change ¬h.Hit (⊥ ⊓ _) _ _
    rw [bot_inf_eq]
    exact h.not_hit_bot t z
  hit_sup c d t z := by
    change h.Hit ((c ⊔ d) ⊓ _) _ _ ↔ _
    rw [inf_sup_right]
    exact h.hit_sup ..
  spoil_eventually _ := eventually_spoil _ b.gamma
  rays := by
    intro Ω δ x v y a u s H _ ok
    refine hn.rays ?_ hr hK
    obtain ⟨d,hd,narrow,e⟩ := ok
    intro ε he
    let η := fun i => f (n.v.depot i).stab * d^n.γ
    have loss : n.B * ∑ i, η i ≤ δ := by
      dsimp [η]
      rw [← Finset.sum_mul, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hd.le _)).trans e
    let c : n.Bouquet :=
      ⟨Ω, ε, η, fun i => (b.zones _ (Shape.Coast.compact_stab _) (Shape.Coast.open_stab _) hd
        (narrow.sub inf_le_left) he).some⟩
    exact ⟨_, c.fragrant hn loss⟩

lemma Breeze.forecast (b : Breeze l γ f) : Forecast l γ f where
  gamma := b.gamma
  positive := b.positive
  sunny h g v r κ B r₀ C _ hg hr hC hK Ω :=
    Breeze.sunny (n := (⟨g,v,r,κ,B,r₀,C,γ,Ω⟩ : h.Nest)) b hg hr hC hK

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Hill

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

theorem advance [HaveLocale] [HaveFans] : Advance where
  forecast l := by
    obtain ⟨γ,f,b⟩ := Hill.breeze l
    exact ⟨γ,f,b.forecast⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
