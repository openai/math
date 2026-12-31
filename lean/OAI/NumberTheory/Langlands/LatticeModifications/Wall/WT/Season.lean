module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Wing.Boarding
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Hall.StageDoor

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
    {ρ : Type} [Finite ρ]
    {a b : ℕ} {d : Dial S σ} {d' : Dial T τ}
    {i : R.I}
    {E : B.Edition ρ}
    {f : Chord (A.usingLabels B.D) σ B ρ} {g : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ)}

/-- A full session on a joint chart at a particular pair of years.
Use with the usual validity hypotheses on each chamber and scaffold. -/
structure Season (A : Ordnance S) (B : Ordnance T)
    (d : Dial S σ) (d' : Dial T τ) (i : R.I)
    (E : B.Edition ρ) (f : Chord (A.usingLabels B.D) σ B ρ)
    (g : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ)) (a b : ℕ) where
  center : Node R.k
  hall : Post.{1} B ρ Unit center
  coherent : hall.Hall E.chart
  left : Wing A d i hall E.chart f a
  right : Wing B d' i hall E.chart (.plain _ g) b

namespace Season

variable (s : Season A B d d' i E f g a b)

def Compares (I : Interval)
    (e : (S.profile i).Aux → ℕ) (e' : (T.profile i).Aux → ℕ)
    (x : Input S i a) (x' : Input T i b) :=
  ∀ j, s.hall.Tunes E.chart j (s.left.entry e x) (s.right.entry e' x') I


variable {j : ℕ} {e : (S.profile i).Aux → ℕ} {e' : (T.profile i).Aux → ℕ}
    {x : Input S i a} {x' : Input T i b}
    (u : Plan (A.usingLabels B.D) d i j e x) (v : Plan B d' i j e' x')

def row (q : B.D.CoinProbe) :=
  s.left.tests u q ∧ s.right.tests v q

def covers (K : Finset ℤ) :=
  s.hall.sectors ⊆ K ∧ u.offer.sectors ⊆ K.image (· + (0-s.left.shift)) ∧
    v.offer.sectors ⊆ K.image (· + (0-s.right.shift))

/-- A sector menu eligible for step-weight comparison at these years.
The sector shifts are arranged to use actual sector indices on the joint Hall. -/
def Listens (P : B.D.Batch) (K) :=
  (∀ i, s.row u v ⟨P.V i,P.plaque i⟩) ∧ s.covers u v K

lemma row_fine : ∀ᶠ q in B.D.fine, s.row u v q :=
  (s.left.fine u).and (s.right.fine v)

lemma covers_large : ∀ᶠ K in atTop, s.covers u v K := by
  have one (X : Finset ℤ) (j : ℤ) : ∀ᶠ K in atTop, X ⊆ Finset.image (·+j) K := by
    filter_upwards [eventually_ge_atTop (X.image (·-j))] with K k
    exact fun δ h => Finset.mem_image.mpr ⟨_,k (Finset.mem_image_of_mem _ h),sub_add_cancel ..⟩
  exact (eventually_ge_atTop _).and ((one _ _).and (one _ _))


lemma hears [R.Valid] (port : B.D.Portrait) (z) :
    ∃ (P : B.D.Batch) (c : P.I → ℂ), ∃ K,
      s.Listens u v P K ∧ P.step c = z := by
  have h : AfterFine B.D (fun V d => s.row u v ⟨V,d⟩) := ⟨‹_›,port,s.row_fine u v⟩
  obtain ⟨P,c,w,hz⟩ := h.batch z
  obtain ⟨K,k⟩ := (s.covers_large u v).exists
  exact ⟨P,c,K,⟨w,k⟩,hz⟩

variable {s u v} {P : B.D.Batch} {K : Finset ℤ}

namespace Listens

variable (k : s.Listens u v P K)
include k

lemma rowsLeft (l) : s.left.tests u ⟨P.V l,P.plaque l⟩ := (k.1 _).1
lemma rowsRight (l) : s.right.tests v ⟨P.V l,P.plaque l⟩ := (k.1 _).2

lemma menuLeft : u.offer.Menu P K (0-s.left.shift) :=
  ⟨fun l => (k.rowsLeft l).1,k.2.2.1⟩

lemma menuRight : v.offer.Menu P K (0-s.right.shift) :=
  ⟨fun l => (k.rowsRight l).1,k.2.2.2⟩

lemma menu {ξ cell} (w : s.hall.Recipe j ξ cell) : w.offer.Menu P K 0 :=
  ⟨fun l => (k.rowsLeft l).2.2, by simp only [add_zero, Finset.image_id']; exact k.2.1⟩

end Listens
end Season
end WT
end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
