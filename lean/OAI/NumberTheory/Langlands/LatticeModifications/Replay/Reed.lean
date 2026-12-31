module

public import OAI.NumberTheory.Langlands.Fock.Belt
import OAI.NumberTheory.Langlands.SbFactor
import Mathlib.Tactic.Linarith

/-! # Negative tails in a belt -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open Fock
open scoped Ac

variable {E D : Ac.{0}} [Abel E] [Abel D]

variable {X Y : E} {f : Mor X Y}

lemma from_epi (h : f.Epic) : ShortExactA f.ker.incl f where
  epic := h
  monic := f.ker.incl_monic
  exact := f.exact_ker

lemma from_mono (h : f.Monic) : ShortExactA f f.range.proj where
  epic := f.range.proj_epic
  monic := h
  exact := f.exact_range

structure Reed (E : Ac.{0}) [Abel E] extends Belt E where
  r : Length E ℝ
  ok : toBelt.Valid r

namespace Reed

variable (b : Reed E) {Z : E} {a c : ℝ}

/-- Cost `a` covers the negative tail at −16. -/
def Soft (X : E) (a : ℝ) : Prop :=
  ∀ ⦃Y⦄ ⦃f : Mor X Y⦄, f.Epic → -(b.deg Y + 16*b.r Y) ≤ a

def bill (X : E) : ℝ := b.deg X + 33*b.r X

lemma adds : Adds b.bill := by
  intro X Y Z _ _ h
  unfold bill
  rw [b.ok.adds h, b.r.add h]; linarith

lemma nn (X) : 0 ≤ b.mass X := (b.r.nonneg _).trans (b.ok.rank_le _)

lemma dd (X) : -b.mass X ≤ b.deg X ∧ b.deg X ≤ b.mass X :=
  abs_le.mp (b.ok.deg_le X)

lemma hi_soft (h : b.hi (-16) X) : b.Soft X 0 := by
  intro Y f hf
  linarith only [b.ok.hi_deg (b.ok.hi_epi hf h)]

lemma lo_soft (h : b.lo (-16) X) : b.Soft X (-(b.deg X + 16*b.r X)) := by
  intro Y f hf
  have s := from_epi hf
  rw [b.ok.adds s,b.r.add s]
  linarith only [b.ok.lo_deg (b.ok.lo_monoMap s.monic h)]


variable {b}

lemma Soft.epi (h : b.Soft X a) {f : Mor X Y} (hf : f.Epic) : b.Soft Y a :=
  fun _ _ k => h (hf.seq k)

lemma Soft.relax (h : b.Soft X a) (ac : a ≤ c) : b.Soft X c :=
  fun _ _ k => (h k).trans ac

lemma Soft.nn (h : b.Soft X a) : 0 ≤ a := by
  have ep : (0 : Mor X 0).Epic := by
    intro y; exact ⟨0, Subsingleton.elim ..⟩
  linarith [h ep,b.dd 0,b.ok.mass_zero,b.r.zero]

lemma Soft.extension {i : Mor X Y} {p : Mor Y Z} (s : ShortExactA i p)
    (hx : b.Soft X a) (hz : b.Soft Z c) : b.Soft Y (a+c) := by
  intro V f hf
  let g := i ≫ₐ f
  let r := g.range
  obtain ⟨u,e⟩ := s.epic.exists_desc (f ≫ₐ r.proj) (by
    intro y hy
    rw [← s.exact.range] at hy
    obtain ⟨x,rfl⟩ := hy
    simpa using Sb.proj_eq_zero.mpr (show f (i x) ∈ r from ⟨x,by simp [g]⟩))
  have hu : u.Epic := by
    have v : (p ≫ₐ u).Epic := e ▸ hf.seq r.proj_epic
    exact v.of_seq
  rw [b.ok.adds r.short, b.r.add r.short]
  linarith only [hx g.factor_epic,hz hu]


lemma Soft.sub {i : Mor X Y} {p : Mor Y Z} (s : ShortExactA i p)
    (h : b.Soft Y a) : b.Soft X (a + (b.deg Z + 16*b.r Z)) := by
  intro V f hf
  have s₁ := from_epi hf
  have s₂ := from_mono (s₁.monic.seq s.monic)
  linarith only [h s₂.epic,b.ok.adds s,b.ok.adds s₁,b.ok.adds s₂,b.r.add s,b.r.add s₁,b.r.add s₂]

variable (b)

lemma paid (X : E) : b.Soft X (b.mass X) := by
  obtain ⟨H,L,_,_,s,d,e,m⟩ := b.ok.cut (-16) X
  exact (Soft.extension s (b.hi_soft d) (b.lo_soft e)).relax
    (by linarith only [m,b.dd L,b.nn H,b.r.nonneg L])

lemma bill_upper (X : E) : b.bill X ≤ 34*b.mass X := by
  unfold bill
  linarith only [b.dd X,b.ok.rank_le X]


lemma bill_sub {f : Mor X Y} (hf : f.Monic) : b.bill X ≤ 35*b.mass Y := by
  have s := from_mono hf
  have k := b.adds s
  have i := b.bill_upper Y
  unfold bill at *
  linarith only [i,k,b.paid Y s.epic,b.r.nonneg f.range.quot]

lemma steep {N : ℝ} (hn : 128 ≤ N) (l : b.lo (-N) X) :
    b.mass X + N*b.r X ≤ -4 * b.bill X := by
  unfold bill
  have hn' := mul_le_mul_of_nonneg_right hn (b.r.nonneg X)
  linarith only [hn',b.r.nonneg X,b.ok.lo_deg l,
    b.ok.lo_mass (b.ok.lo_mono l (by linarith only [hn]))]

variable {b}

lemma Soft.mass (h : b.Soft X a) : b.mass X ≤ b.bill X + 2*a := by
  obtain ⟨H,L,_,_,s,d,e,m⟩ := b.ok.cut 0 X
  unfold bill
  linarith only [m,b.r.nonneg H,b.ok.hi_mass d,b.ok.lo_mass e,h s.epic,b.ok.adds s,b.r.add s]

lemma Soft.pull {N : ℝ} (hn : 128 ≤ N) (f : Mor X Y)
    (l : b.lo (-N) f.ker.obj) (h : b.Soft Y a) :
    let d := b.bill Y - b.bill X + 3*a
    b.mass f.ker.obj + N*b.r f.ker.obj + b.mass f.range.quot ≤ 4*d ∧
      b.Soft X (128*d) := by
  have m := b.steep hn l
  have v := h.epi f.range.proj_epic
  have t := mul_nonneg (show 0 ≤ N by linarith) (b.r.nonneg f.ker.obj)
  have j : b.deg f.range.quot + 16*b.r f.range.quot ≤ b.bill f.range.quot := by
    unfold bill
    linarith [b.r.nonneg f.range.quot]
  dsimp only
  constructor
  · linarith [b.adds f.short_factor,b.adds f.range.short,v.mass,h.nn,b.nn f.range.quot]
  · exact (extension f.short_factor (b.paid _) (h.sub f.range.short)).relax (by
      linarith [b.adds f.short_factor,b.adds f.range.short,v.mass,h.nn,
        b.nn f.range.quot,b.nn f.ker.obj])

lemma Soft.map {F : AF E D} {b' : Reed D} {k : ℝ}
    (h : b.Soft X a) (hk : 0 ≤ k)
    (sc : b.toBelt.Scales b'.toBelt F k)
    (ex : ∀ ⦃A B C : E⦄ ⦃i : Mor A B⦄ ⦃p : Mor B C⦄, ShortExactA i p →
      ShortExactA (F.map i) (F.map p))
    (rk : ∀ V, b'.r (F V) = k * b.r V) :
    b'.Soft (F X) (k*a) := by
  obtain ⟨H,L,_,_,s,d,e,_⟩ := b.ok.cut (-16) X
  exact (extension (ex s) (b'.hi_soft (sc.hi d)) (b'.lo_soft (sc.lo e))).relax (by
    rw [sc.deg,rk]
    linarith only [mul_le_mul_of_nonneg_left (h s.epic) hk])

end Reed

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
