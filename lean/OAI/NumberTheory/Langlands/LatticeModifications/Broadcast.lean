module

public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainPostmark
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.NetCmd
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.MaskPrice
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Detector

/-!
# Arithmetic broadcasts

On an abstract system, a broadcast offers kernel cuts on demand,
cost-free; a screen plays these offers back in actual realizations:
one prep license for the entire mission, and specialized cuts with
the full detector guarantee through the lag.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Rates EN _root_.Filter
open scoped Ac

variable {F : Type} [Field F] [NumberField F]

/-- All the remote kernel choices for every net of claims. -/
structure Broadcast (S : FieldSetup F) (B : Backdrop) (W : WireSys B.N) (f : Face) (t : Tuner) where
  raw {m : Micro} {w : Stock m} {R : Reel S.clock} (k : Hire w R) (g : R.Groups)
    (n : g.Color → NetCmd S f R) : B.Post W (w.lab B.rates S.chassis)
  heat {s : ℝ} (q : Setup B.rates t S.chassis s)
    (n : q.g.Color → NetCmd S f q.R) : B.Post W q.lab

variable {S : FieldSetup F} {B : Backdrop} {f : Face} {t : Tuner}
  {W : WireSys B.N} [GenericKit.{0}] [VelocityKit.{0}]
  {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}


namespace Rates.Press

variable {ι : Type} [Fintype ι] {A : Lab B.K} {bank : Option ι → Lab B.K}
  (M : Press A bank)

/-- Generic kernel of the actual bundle mask morphism. -/
abbrev sigKer (a : M.Prep o.vox) (k : M.Cuts o.vox) : o.vox.cuts A :=
  ((gen o.C).map (M.mask a k)).ker

end Rates.Press

namespace Mission

abbrev Seat (x : Mission W o l y) (f : Face) := ∀ i, (x.terrain i).Center f

variable (x : Mission W o l y) (c : x.Seat f)

structure Reads {m : Micro} {w : Stock m} {R : Reel S.clock} (b : Band S.chassis R)
    (cap L : ℝ) {g : R.Groups} {M : b.Layout B.rates g w}
    (a : M.Prep o.vox) (k : x.I → M.Cuts o.vox) (n : g.Color → NetCmd S f R)
    (p : B.Post W (w.lab B.rates S.chassis)) : Prop where
  receives : x.Receives p (fun j => M.sigKer a (k j))
  encloses : ∀ᶠ j in x.U.f, ∀ i, (n i).Hot g i (c j) L →
    Encloses o.vox m cap (b.energy o.choir m g (some i)) (k j i)
      ((n i).net b o.choir g i (c j))

end Mission

namespace Broadcast

variable (φ : Broadcast S B W f t) (x : Mission W o l y) (c : x.Seat f)


structure Screen (cutoff : ℝ) : Prop where
  valid : x.Valid
  tuner : o.tuner = t
  raw {m : Micro} {w : Stock m} {R : Reel S.clock} {k : Hire w R} {g : R.Groups} :
    cutoff ≤ m.M → k.RawFits g →
    ∃ (M : k.Layout B.rates t S.chassis g) (a : M.Prep o.vox), k.License a ∧
      ∀ n, ∃ h, x.Reads c (k.raw t S.chassis) (rawCap m) m.coarse a h n (φ.raw k g n)
  heat {s : ℝ} {q : Setup B.rates t S.chassis s} :
    cutoff ≤ s → q.Fits →
    ∃ (M : q.Layout) (a : M.Prep o.vox), q.License a ∧
      ∀ n, ∃ h, x.Reads c q.band (cap s) (body s) a h n (φ.heat q n)

variable {φ x c}

lemma Screen.mono {z z' : ℝ} (h : φ.Screen x c z) (e : z ≤ z') : φ.Screen x c z' where
  valid := h.valid
  tuner := h.tuner
  raw h' := h.raw (e.trans h')
  heat h' := h.heat (e.trans h')

end Broadcast
end OAI.NumberTheory.Langlands.LatticeModifications
