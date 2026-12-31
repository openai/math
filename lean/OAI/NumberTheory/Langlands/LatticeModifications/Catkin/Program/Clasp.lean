module

public import OAI.NumberTheory.Langlands.LatticeModifications.Catkin.Register
import OAI.NumberTheory.Langlands.LatticeModifications.TrajResidue

/-!
# Plate clasp

Given a claimed price, issue paired reading Plates realizing it
as a Claim for the lease. Base representative matches exactly,
arm is shifted by the canonical offset (rather than
the witness offset; the discrepancy will be small enough).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Catkin

open Link Tags.String MGL Filter Insertion FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {L : Patch l} {h : L.Fit} {K : Type*} {M : Program h K}
  {I : Type*} {U : UFrame I} {q : ℕ → S.QuakeShape} {r : Station I l q}
  {A : Badges} {d δ : ℝ} {a : L.Around d δ r A}
  {Ω : Set (Offset S.n F)} {ρ : ℝ}

namespace Program

structure Clasp (M : Program h K) (a : L.Around d δ r A)
    {i} (P : r.poses A i) (y : Bool → l.RootDay L.q.shape)
    (X : Bool → l.Plate L.q.shape false) : Prop where
  presents (b) : (l.dawn _).Presents (X b) (y b)
  base : toAuto (X false).h = P.label (a.bay false)
  arm : (X true).h = (X false).h * Offset.adel M.g₀

def Dry (M : Program h K) (F₀ : S.Metar) (s ρ : ℝ) : Prop :=
  ∀ (X : l.Plate L.q.shape false) y, (l.dawn _).Presents X y →
    toAuto X.h ∈ M.lights {M.g₀} → (∃ z ∈ M.Y, Synch (M.γ * ρ) z y) →
    X.Weather F₀ s ρ

abbrev pair (h : L.Fit) (X : Bool → l.Plate L.q.shape false) :
    h.tiara.Plates l := fun d => X (L.lane d)


variable {i : I} {P : r.poses A i} {y : Bool → l.RootDay L.q.shape}
  {X : Bool → l.Plate L.q.shape false}
  {v : PieSeason} {F₀ : S.Metar}

namespace Clasp

variable (cl : M.Clasp a P y X)
include cl

lemma arm_label : toAuto (X true).h =
    (Offset.adel M.g₀)⁻¹ • P.label (a.bay false) := by
  rw [cl.arm,toAuto_mul,cl.base]

variable (sp : M.Spot a Ω ρ P y)
include sp

lemma mild {s} (dry : M.Dry F₀ s ρ) :
    Garland.Mild (pair h X) F₀ s ρ := by
  have label b : toAuto (X b).h ∈ M.lights {M.g₀} := by
    cases b
    · rw [cl.base]; exact .inl sp.base
    · exact .inr ⟨(_,M.g₀), ⟨sp.base,rfl⟩, cl.arm_label.symm⟩
  exact fun _ => dry _ _ (cl.presents _) (label _) (sp.anchor _)

lemma ratio (pos : 0 < M.depth ρ) : Tiara.Ratio (pair h X) M.g₀ := by
  have e : (X true).degree = (X false).degree := by
    rw [(cl.presents _).degree,(cl.presents _).degree]
    have fast := (L.q.arr false).boxSpeed_fast p.2.pos h.span.native
    exact ((Box.lat sp.contact (Fin.last _)).redDegree (mul_pos (fast.pos _) pos)).symm
  constructor
  · simpa only [pair,h.lane_dock] using cl.arm
  · simp only [pair,h.lane_dock]; exact e

end Clasp

abbrev ticket (M : Program h K) (k : K) (ρ) (X : Bool → l.Plate L.q.shape false) :=
  Tiara.Read M.D M.K₀ (M.o k) M.ranking ρ (pair h X)

/-- Spot, clasp and metering coupon for an arbitrary claim. -/
lemma clasp {lo hi H k} (c : M.claim a Ω ρ H k ⟨i,P⟩ lo hi)
    (bound : ρ / v.B ≤ M.error ρ) :
    ∃ Q y X, Peek P Q ∧ M.Spot a Ω ρ Q y ∧ M.Clasp a Q y X ∧
      v.Claim ρ H lo hi (M.ticket k ρ X) := by
  obtain ⟨y,add,bal,v,s,rd,rfl,t⟩ := c
  obtain ⟨Q,peek,sp⟩ := s.spot
  obtain ⟨x,hx⟩ := toAuto_surjective (Q.label (a.bay false))
  obtain ⟨X,hrep,presents,prices⟩ :=
    rd.coupon (fun b => if b then x * Offset.adel M.g₀ else x) rfl
  obtain ⟨exact,bill,read,low,e⟩ := prices k
  refine ⟨Q,y,X,peek,sp,⟨presents,by rw [hrep]; exact hx, by rw [hrep,hrep]; rfl⟩, ?_, ?_⟩
  · obtain ⟨_,_,_,sees,eq⟩ := read
    exact .inr ⟨bill, ⟨_,_,by simp,sees,eq⟩, sub_le_sub low bound⟩
  · rcases t with rfl|⟨ne,rfl⟩
    · exact .inl le_rfl
    obtain ⟨rfl,_,eq⟩ := e ne
    exact .inr ⟨bill, read, add_le_add eq.ge bound⟩

end Program
end OAI.NumberTheory.Langlands.LatticeModifications.Catkin
