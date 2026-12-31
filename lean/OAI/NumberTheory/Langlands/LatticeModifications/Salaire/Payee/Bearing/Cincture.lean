module

public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee.Bearing

/-!
Fee relief yields Ector on salary rays.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory
open Emission Supply PIT Cuisine Hold
open scoped Ac Topology

namespace Salaire

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face}
variable [Serre.Available.{0}]

namespace Payee
open Flight
variable {g : Payee x U m Y}
variable {C D : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]
variable (gen : g.B.seeds.Rep C) (j : Step → g.Acorn) (s : Sky Unit D E) (F : C⥤D)

namespace Bearing
variable {gen j s F} (b : Bearing gen j s F) (r : Groove j) {vol rate} (c : g.Canopy vol rate)

def bib (c : g.Canopy vol rate) {a : g.Seed} (p : g.live a (j 0).packet) :
    Bib (j 0).rider (sun s F) b.z (g.grain a) :=
  ⟨gen.obj a, b.nest p, b.nest_monic c _⟩

variable {A : C}

def start {a : g.Seed} (p : g.live a (j 0).packet) (i : A ⟶ gen.obj a) :=
  s.map 0 (F.map i) ≫ₐ b.nest p

include r c in
lemma enters {u : g.Turf} {d e : g.D} (p : (j 0).Pos (u, d)) (q : (j 0).Pos (u, e))
    (h : g.head.eff (d - e)) (i : A ⟶ gen.obj (u, d))
    (driven : ∀ t, 0 ≤ t → (s.map t (F.map i)).Monic) :
    (b.bib c ((j 0).live_pos c.head q)).Enters
      (b.start ((j 0).live_pos c.head p) i) := by
  refine ⟨i ≫ gen.map (g.lower u h), ?_, ?_⟩
  · intro t ht
    have ht' := (j t).live_pos c.head (r.later c.head p ht)
    have ht'' := (j t).live_pos c.head (r.later c.head q ht)
    change (s.map t (F.map (_ ≫ _))).Monic
    erw [F.map_comp, Sky.map, AF.onTri_comp]
    refine (driven t ht).seq (.of_seq (g := b.nest ht'') ?_)
    erw [b.lower c h ht' ht'']
    exact b.nest_monic c _
  · erw [Sun.map_comp, Mor.seq_assoc]
    exact congrArg (_ ≫ₐ ·) (b.lower c h _ _)

include c in
lemma fills {a : g.Seed} (p : g.live a (j 0).packet) {ε δ : ℝ}
    (earn : vol ((j 0).width a) ≤ rate ((j 0).width a) ((j 0).fee a) + δ)
    (bound : PIT.rank g.M U (g.grain a).box * δ ≤ ε) :
    (b.bib c p).Fills ε := by
  have raw := c.worth.price (g.wave c.year (c.head.bright p).1)
  have view := (len E).iso (b.iso _ _ p)
  change len E (b.z (meal U g.p (g.plate a (j 0).packet).box)) ≤ len E (s.val 0 (F.obj (gen.obj a))) + ε
  rw [view, b.scales.len_mul, b.scales.len_mul, one_mul, one_mul, c.price p]
  refine raw.le.trans ?_
  rw [Acorn.width_eq, Acorn.fee_eq]
  apply le_trans (mul_le_mul_of_nonneg_left earn (g.mass_nn ..))
  rw [mul_add, Acorn.mass_eq]
  exact add_le_add (le_refl _) bound

private theorem on_band {d : g.D} {l n : Qty}
    (pos : g.head.pos l (d + (j 0).d)) (q : g.head.pos n (d + (j 0).d))
    {u} (p : Band (j 0).rider l n u) :
    (j 0).Pos (⟨u, p.1.1⟩, d) := by
  change g.head.pos ((j 0).rider.width u) (d + _)
  rcases p.2 with h|h <;> rwa [h]

private def lens (r : Groove j) (c : g.Canopy vol rate) {d : g.D} {l n : Qty}
    (pos : g.head.pos l (d + (j 0).d)) (q : g.head.pos n (d + (j 0).d)) :
    Hold.Lens (j 0).rider (sun s F) b.z (Band (j 0).rider l n) where
  bib h := b.bib c ((j 0).live_pos c.head (on_band pos q h))
  bright h := b.bright r c (on_band pos q h)
  ride h k f := by
    have h₀ := on_band pos q h
    have k₀ := on_band pos q k
    refine ⟨gen.map (g.across f d), ?_, b.across_iso r c f h₀ k₀⟩
    exact b.across c f ((j 0).live_pos c.head h₀) ((j 0).live_pos c.head k₀)

omit [Serre.Available] in
private theorem room (x : ℝ) {ε : ℝ} (p : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ x * δ ≤ ε := by
  have h : 0 < max 1 x := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨_, div_pos p h, (mul_le_mul_of_nonneg_right (le_max_right 1 x) (div_pos p h).le).trans ?_⟩
  exact (mul_div_cancel₀ _ h.ne').le

include r c in
theorem ector {a : g.Seed} (p : (j 0).Pos a) (i : A ⟶ gen.obj a)
    (driven : ∀ t, 0 ≤ t → (s.map t (F.map i)).Monic) :
    Ector (j 0).rider (sun s F) b.z (b.start ((j 0).live_pos c.head p) i) where
  monic := (driven 0 le_rfl).seq (b.nest_monic c _)
  nearly here w hw ε hp := by
    obtain ⟨δ, δp, bound⟩ := room (PIT.rank g.M U w.box) hp
    obtain ⟨d, l, aa, ww, m⟩ := c.relief here.2 p hw.2 δ δp
    obtain ⟨e, rfl⟩ : ∃ e, d = e + (j 0).d := ⟨_, (sub_add_cancel ..).symm⟩
    change g.head.eff (a.2 + (j 0).d - _) at l
    rw [add_sub_add_right_eq_sub] at l
    refine ⟨b.lens r c aa ww, b.enters r c p aa l i driven, ?_⟩
    exact b.fills c (a := (⟨w, hw.1⟩, e)) _ m bound

end Bearing
end Payee
end Salaire

end OAI.NumberTheory.Langlands.LatticeModifications
