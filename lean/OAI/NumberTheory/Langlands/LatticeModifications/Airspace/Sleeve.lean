module

public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace.Mooring
public import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Stage

/-!
# Issue rectangular boxes at the billed depth
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Airspace

open Worth Wall Campaign Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {s : Spire l} {Ω : Set (Offset S.n F)}
  {a : Airspace s} {k : Mask S}

open Dispatch

def wing (b : a.Note Ω) (leg : Bool) : Wing s.q :=
  ⟨b.x (leg,()), b.foot (leg,())⟩

def sleeve (b : a.Note Ω) (R p : ℝ) : Box s :=
  ⟨wing b false, wing b true, R/2, R, p⟩

lemma sleeve_tube (b : a.Note Ω) (R p c) : (sleeve b R p).tube c = a.strip b c := by
  ext x
  rw [mem_strip]
  constructor
  · rintro ⟨⟨L,u⟩,⟨R,v⟩⟩
    refine ⟨L,R,Scene.Near.symm ?_⟩
    rintro ⟨_|_,⟨⟩⟩
    exacts [u,v]
  · rintro ⟨L,R,y⟩
    have h := Scene.Near.symm y
    exact ⟨⟨L,h (false,())⟩,⟨R,h (true,())⟩⟩

def Shallows (c : s.Pair → ℝ) (Z : Finset (Box s)) : Prop :=
  ∀ B ∈ Z, 0 < B.a ∧ B.a < B.b ∧ ∀ y ∈ B.tube B.a, B.p ≤ c y

lemma ReadsStrip.boxes {p : a.Quote Ω} {c} {L : a.ScopeGlass Ω}
    (h : ReadsStrip L k p c) :
    ∃ Z, Shallows c Z ∧ ∀ {f}, Pays Z f →
      ∀ b ∈ L.watch, ∀ y ∈ a.strip b L.R, c y ≤ f y := by
  classical
  choose z hz using fun b : L.watch => h.sel b.prop
  let g (b : L.watch) := sleeve b.val L.R (p (z b) b.val.x)
  refine ⟨Finset.univ.image g,?_,?_⟩
  · intro B hB
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hB
    refine ⟨half_pos L.pos,half_lt_self L.pos, ?_⟩
    unfold g
    rw [sleeve_tube]
    exact fun _ hy => (h.flat b.prop _ (hz b) _ hy).ge
  intro f pay b hb y hy
  rw [h.flat hb _ (hz ⟨b,hb⟩) _ (a.strip_anti b (half_lt_self L.pos).le hy)]
  refine pay (g ⟨b,hb⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) _ ?_
  unfold g
  rw [sleeve_tube]
  exact hy

end OAI.NumberTheory.Langlands.LatticeModifications.Airspace
