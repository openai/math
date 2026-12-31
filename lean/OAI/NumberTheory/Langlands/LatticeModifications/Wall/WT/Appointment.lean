module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Customs
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Passage

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall
open AG Filter Lab Setting Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]

namespace WT
open Lamp Mint

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {a : ℕ} {d : Dial S σ}
    {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ} {x : Input S i a}

abbrev daily (A : Ordnance S) (d : Dial S σ) (i : R.I) (y : Years S a A.floor) :=
  homePost A d y.2.1 i Unit

/-- A recipe representing a bounded marked cycle with fixed aux decoration
and homogeneous grade, in a specified radius. Its year may also be enlarged. -/
structure Plan (A : Ordnance S) (d : Dial S σ) (i : R.I) (j : ℕ) (e) (x : Input S i a) where
  year : Years S a A.floor
  cell : (daily A d i year).cells
  recipe : (daily A d i year).Recipe j (year.2.1.legend i e x) cell

namespace Plan

abbrev offer (t : Plan A d i j e x) := t.recipe.offer

lemma paid (t : Plan A d i j e x) : (charged R).sign A d i j e x t.offer :=
  ⟨t.year,t.cell,t.recipe,rfl⟩

lemma paid_iff {u} :
    (charged R).sign A d i j e x u ↔ ∃ t : Plan A d i j e x, t.offer = u := by
  constructor
  · rintro ⟨y,c,r,rfl⟩
    exact ⟨⟨y,c,r⟩,rfl⟩
  · rintro ⟨t,rfl⟩
    exact t.paid


variable (t : Plan A d i j e x) {y : Years S a A.floor} (h : t.year ≤ y)

def path := (t.year.2.1.step y.2.1 h i Unit).roof

abbrev Taking (k : (daily A d i y).cells) :=
  Post.Pass A (daily A d i t.year) (daily A d i y) (.refl ..) 0 (t.path h) t.cell k

lemma reached [EAPI R.k] [ReelLegible R] :
    (t.path h).pull (t.year.2.1.legend i e x) = y.2.1.legend i e x := by
  rw [path,Node.Map.pull_roof]
  exact t.year.2.1.legend_step y.2.1 h i e x

end Plan

variable [Subsingleton R.I] [HomeAPI R]
    (A0 : A.WTReady) (d0 : d.Valid)
include A0 d0

omit [ReelLegend R] [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] in
lemma daily_valid (y : Years S a A.floor) :
    (daily A d i y).Valid (A.alcove d) :=
  HomeAPI.post A0.body d0 y.2.1 y.2.2 i Unit

lemma Plan.advance (t : Plan A d i j e x) {y : Years S a A.floor} (h : t.year ≤ y) :
    Post.Door A (daily A d i t.year) (daily A d i y) (.refl ..) 0 (t.path h) := by
  have p := HomeAPI.straight A0.body d0 (chamber_into A (takes_itself d))
    (GlowAPI.down t.year.2.1 y.2.1 h i Unit) (t.year.2.1.down_band y.2.1 h i Unit).subset
  rw [Pi.one_apply, R.pitch_one] at p
  exact ⟨p, keystone_anti R h.1⟩

end WT
end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
