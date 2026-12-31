module

public import OAI.NumberTheory.Langlands.LatticeModifications.Broadcast
public import OAI.NumberTheory.Langlands.LatticeModifications.Buzz

/-!
# Detector banks making a broadcast

Reduction to separate banks. Note in particular that an asymptotic
incidence for specialized masks would not give the stated conclusion
about *the* kernels through a mission unless it lifted through all
the kernel operations. Here we use the full specialization of
cuts, exactly compatible with all PP (in the lag).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Rates EN _root_.Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {f : Face} {W : WireSys B.N}

structure ArchFlash (S : FieldSetup F) (B : Backdrop) (W : WireSys B.N) (f : Face) where
  bank {R : Reel S.clock} (b : Band S.chassis R) (m : Micro) (cap L : ℝ)
      (g : R.Groups) (i : g.Color) (n : NetCmd S f R) :
    B.Post W (b.bank B.rates g (some i))

section roll

namespace Rates.Press

variable {ι : Type} [Fintype ι] {A : Lab B.K} {bank : Option ι → Lab B.K}
  (M : Press A bank)

abbrev Instr := Mor (B.rep.wire A) (B.rep.wire M.out)

def roll (a : M.Instr) (p : ∀ i, B.Post W (bank (some i))) : B.Post W A :=
  W.pre a (Finset.univ.sup fun i => B.send W (M.parts i).symm (B.parcel W (p i) ⊤))


variable [GenericKit.{0}] [VelocityKit.{0}]

def render (o : Outpost B) (a : M.Instr) : M.Prep o.vox :=
  o.cast.map a

end Rates.Press

namespace Mission.Valid

variable [GenericKit.{0}]
  {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape} {x : Mission W o l y}
  (h : x.Valid)
include h

lemma sumPost {ι : Type} {A : Lab B.K} {p : ι → B.Post W A} {q : ι → x.I → B.Post o.sys A}
    (s : Finset ι) (hp : ∀ i, x.Receives (p i) (q i)) :
    x.Receives (s.sup p) (fun j => s.sup fun i => q i j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact h.bot
  | @insert i s _ ih =>
    simp only [Finset.sup_insert]
    exact h.sup (hp i) ih

variable [VelocityKit.{0}]

lemma roll {ι : Type} [Fintype ι] {A : Lab B.K} {bank : Option ι → Lab B.K}
    (M : Press A bank) (a : M.Instr) (p : ∀ i, B.Post W (bank (some i)))
    (q : x.I → M.Cuts o.vox) (hp : ∀ i, x.Receives (p i) (fun j => q j i)) :
    x.Receives (M.roll a p) (fun j => M.sigKer (M.render o a) (q j)) := by
  simp_rw [Press.sigKer, Press.ker_mask]
  refine h.pre _ (h.sumPost (q := fun i j => M.cylinder (q j) i) _ ?_)
  exact fun i => h.send _ (h.parcel (hp i) h.top)

end Mission.Valid
end roll

namespace ArchFlash

variable (φ : ArchFlash S B W f)

variable {R : Reel S.clock} {g : R.Groups} {m : Micro} {w : Stock m}

def roll (b : Band S.chassis R) (cap L : ℝ) (M : b.Layout B.rates g w)
    (a : M.Instr) (n : g.Color → NetCmd S f R) :
    B.Post W (w.lab B.rates S.chassis) :=
  M.roll a (fun i => φ.bank b m cap L g i (n i))

variable [GenericKit.{0}] [VelocityKit.{0}]
  {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

/-- Every bank works, independently. -/
structure Plays (x : Mission W o l y) (c : x.Seat f) (N : ℝ) : Prop where
  valid : x.Valid
  specializes {R : Reel S.clock} {b : Band S.chassis R} {m : Micro} {cap L : ℝ} :
    N ≤ b.zoom.M → b.BuzzOK m cap L →
    ∀ g i n, ∃ p, x.Receives (φ.bank b m cap L g i n) p ∧
      ∀ᶠ j in x.U.f, n.Hot g i (c j) L →
        Encloses o.vox m cap (b.energy o.choir m g (some i)) (p j)
          (n.net b o.choir g i (c j))


variable {φ} {x : Mission W o l y} {c : x.Seat f} {N : ℝ}

lemma Plays.roll (h : φ.Plays x c N)
    {b : Band S.chassis R} (zoom : N ≤ b.zoom.M) {cap L : ℝ} (hb : b.BuzzOK m cap L)
    (M : b.Layout B.rates g w) (a : M.Instr) (n : g.Color → NetCmd S f R) :
    ∃ q, x.Reads c b cap L (M.render o a) q n (φ.roll b cap L M a n) := by
  choose p hp hc using fun i => h.specializes zoom hb g i (n i)
  exact ⟨fun j i => p i j, h.valid.roll M a _ _ hp, eventually_all.mpr hc⟩

end ArchFlash


namespace ArchFlash

variable [GenericKit.{0}] [VelocityKit.{0}]

/-- A source of shared licenses for a fleet of outposts.
Ripeness hypotheses only required when there actually is an outpost.
`N` is the detector lower zoom cutoff; `D` the cutoff on requested setups.
-/
structure Sponsor (S : FieldSetup F) (t : Tuner) (serve : Outpost B → Prop)
    (N D : ℝ) : Prop where
  tuner {o} : serve o → o.tuner = t
  raw {m : Micro} {w : Stock m} {R : Reel S.clock} {k : Hire w R} {g : R.Groups} :
    D ≤ m.M → k.RawFits g →
    ∃ (M : k.Layout B.rates t S.chassis g) (a : M.Instr),
      N ≤ m.M ∧ ∀ o, serve o → k.License (M.render o a) ∧
        (k.raw t S.chassis).BuzzOK m (rawCap m) m.coarse
  heat {s : ℝ} {q : Setup B.rates t S.chassis s} :
    D ≤ s → q.Fits →
    ∃ (M : q.Layout) (a : M.Instr),
      N ≤ q.band.zoom.M ∧ ∀ o, serve o → q.License (M.render o a) ∧
        q.band.BuzzOK q.m (cap s) (body s)


variable {t : Tuner} {serve : Outpost B → Prop} {N D : ℝ}

theorem Sponsor.broadcast (s : Sponsor S t serve N D) (φ : ArchFlash S B W f) :
    ∃ ψ : Broadcast S B W f t, ∀ {o : Outpost B}, serve o →
      ∀ {l : S.Scope o.p} {y} {x : Mission W o l y} {c},
        φ.Plays x c N → ψ.Screen x c D := by
  classical
  choose r a hr using @s.raw
  choose e b he using @s.heat
  let ψ : Broadcast S B W f t :=
    { raw := fun {m _ _} k g n =>
        if d : D ≤ m.M ∧ k.RawFits g then
          φ.roll (k.raw _ _) (rawCap m) m.coarse (r d.1 d.2) (a d.1 d.2) n
        else ⊥
      heat := fun {s} q n =>
        if d : D ≤ s ∧ q.Fits then
          φ.roll q.band (cap s) (body s) (e d.1 d.2) (b d.1 d.2) n
        else ⊥ }
  refine ⟨ψ, ?_⟩
  intro o ok _ _ x c h
  refine ⟨h.valid,s.tuner ok,?_,?_⟩
  · intro m w R k g z p
    obtain ⟨zoom,hp⟩ := hr z p
    refine ⟨_,_,(hp o ok).1,fun n => ?_⟩
    simp only [ψ, dite_eq_left (And.intro z p)]
    exact h.roll zoom (hp o ok).2 _ _ _
  · intro s q z p
    obtain ⟨zoom,hp⟩ := he z p
    refine ⟨_,_,(hp o ok).1,fun n => ?_⟩
    simp only [ψ, dite_eq_left (And.intro z p)]
    exact h.roll zoom (hp o ok).2 _ _ _

end ArchFlash

end OAI.NumberTheory.Langlands.LatticeModifications

