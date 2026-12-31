module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep.Rates
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Sweep
import OAI.NumberTheory.Langlands.MovesBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower

/-!
# Sweep pool across blocks

Like `Crop.Charts`, but with pose token and specs in all blocks at once.
One pool with these specs permits `Woven` for each block in that pool.
Uses per-lane ideas of `Crop.Sweep` on this pool.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Crop ArithmeticIntersections.Reel BLine FB

variable {a : Trial w} {i : a.I} {L : Lineup a i}
  {D : L.Decks} {H : ℝ} {C : w.B → ℝ}

/-- Session signifying a mixed pool is live (otherwise wiggle specs void). -/
structure Session (L : Lineup a i) (D : L.Decks) (H : ℝ) (C : w.B → ℝ) : Prop where
  pos : 0 < H
  active : ∃ s, L.Good D H C s

namespace Session

open CategoryTheory.Langlands

variable (r : Session L D H C)

include r

@[implicit_reducible] def pool : Pool where
  X := L.Seats D
  Token := a.Pose i
  admits := L.Fits D H C
  H _ := H
  same s t := L.Good D H C s ∧ L.Good D H C t ∧ L.Same D s t
  path s := L.Affine D s ∧ ∃ y, ∀ t ∈ span, L.Fits D H C (s t) y
  tiny t s u := L.Good D H C s ∧ L.Good D H C u ∧ L.Tiny D H t s u ∧ t ∈ Set.Icc 0 1
  top := H
  exists_pair := r.active
  pos _ := r.pos
  bound _ := le_rfl
  same_level e := ⟨e.1, e.2.1, rfl⟩
  path_level _ _ _ := rfl
  path_token e := e.2
  tiny_level e := ⟨e.1, e.2.1, rfl⟩
  tiny_range e := e.2.2.2

@[implicit_reducible] def lane (b : w.B) (j : L.Index b) :
    Lane r.pool (L.jobs b j) p where
  loft := (D b).loft j
  seat s := s b j
  route y := L.routes y b j

lemma warm (b j) {s} (hs : r.pool.active s) : (r.lane b j).Warm s := by
  obtain ⟨_, h⟩ := hs
  exact fun t => ⟨_, (h b j).holds t⟩

lemma cap (b j) {s} (hs : r.pool.active s) :
    |(r.lane b j).correction s| ≤ C b * r.pool.H s * (L.jobs b j).aperture := by
  obtain ⟨_, h⟩ := hs
  exact (h b j).abs_correction_le

variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
  {K : LabelKit} {R : RateAtlas K}
  {A : Ac.{0}} [Abel A] [TauDepth A] [Measured A] [LengthComplete A]
  [LocalCore A] [SemTensor A] [TailTensor A]

@[implicit_reducible] def season (q : Singer R p A) :
    Season (Hall p) (system A) r.pool where
  arc T s := q.vocal.Stage q.choir T ∧ L.Motion D T.study T.U s ∧
    ∀ z, pt z ∈ T.U → r.pool.active (s z)
  data h := ⟨h.1.valid, h.1.filmed, fun hz => h.2.2 _ hz, harmOn_const _⟩

open Digit Lab

-- As in Crop.Charts.valid but using the joint pool.
lemma valid [Digit.ShellAPI] (q : Singer R p A) (b j) :
    (r.lane b j).Valid (q.ink (r.season q)) q.choir where
  pose h u := ⟨(h b j).sane u, (h b j).bounded u, .inl ((h b j).holds u)⟩
  affine e := e.1 b j
  tiny e := ⟨r.warm _ _ e.1, r.warm _ _ e.2.1, e.2.2.1 b j⟩
  upper u :=
    let E := ((D b).loft j).env u
    letI : PPower p.val E.lab := inferInstanceAs (PPower p.val E.Rel)
    q.record _ E.lab (fun s : r.pool.X => (s b j u).upper)
      (by
        rintro s ⟨_, h⟩
        exact ((h b j).holds u).ready.upper.valid)
      (fun _ _ e => (e.2.2 b j u).1)
      (fun _ e => (e.1 b j u).upper)
      (fun _ _ e => ⟨e.1, (e.2.1 b j).upper u⟩)
  lower u :=
    let E := ((D b).loft j).env u
    letI : PPower p.val E.lab := inferInstanceAs (PPower p.val E.Rel)
    q.record _ E.lab (fun s : r.pool.X => (s b j u).lower)
      (by
        rintro s ⟨_, h⟩
        exact ((h b j).holds u).ready.lower.valid)
      (fun _ _ e => (e.2.2 b j u).2)
      (fun _ e => (e.1 b j u).lower)
      (fun _ _ e => ⟨e.1, (e.2.1 b j).lower u⟩)

/-- From pooled sweeps to the certificate for this deck tuple. -/
lemma cert [SnapshotAPI] (q : Singer R p A) (run : q.vocal.Runs q.choir)
    {α δ : ℝ} {cost : a.Pose i → ℝ → ℝ} {v}
    (h : SweepCert (r.season q) α δ H (L.corr D) cost v)
    (rain : a.Pose i → ℝ) (e : ∀ y, Rates.scan H α (cost y) = rain y) :
    L.Cert D H C δ rain v where
  hit hf := by rw [← e]; exact h.hit hf
  same hs ht eq := (h.same ⟨hs, ht, eq⟩).symm
  tiny hs hu ht z := h.move (.tiny ⟨hs, hu, z, ht⟩)
  affine {s _ _} ha hf ht :=
    h.move (Move.path (P := r.pool) (z := s) ⟨ha, _, hf⟩ ht)
  motion {q} ha {U} o sub s m g :=
    h.movie o (by
      intro V op sub'
      obtain ⟨T, hT, rfl, rfl⟩ := run q V ha op (sub'.trans sub)
      exact ⟨T, rfl, SnapshotAPI.rules hT.valid, hT, fun b j =>
        ⟨fun u => ((m b j).upper u).mono sub',
         fun u => ((m b j).lower u).mono sub'⟩, fun z hz => g z (sub' hz)⟩)

/-- Block weave in the joint pool, given lab presentation of block poses. -/
lemma woven [VelocityKit.{0}] [Digit.ShellAPI] [KnifeAPI] [StuntAPI] [PrepAPI]
    (q : Singer R p A) (hc : (system A).Convolution)
    (b : w.B) {W α δ : ℝ} (s : Crop.Schedule (L.jobs b) W (C b) α δ)
    (air : Air (L.jobs b) q.vox)
    (present : ∃ P : Parts (a.partLab R i b) (fun j => (L.jobs b j).lab R),
      ∀ y, Rates.strum q.vox _ P (L.routes y b) = a.partCut q.vox i y b) :
    Woven (r.season q) W (q.row (a.partLab R i b)) (L.rate C b)
      (fun s => (D b).correction (s b)) (fun y => a.partCut q.vox i y b) := by
  obtain ⟨P, h⟩ := present
  refine (q.show s hc air P (r.lane b) (r.valid q b)
    (fun j _ => r.cap b j)).congr (fun _ y _ => h y)

end Session
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Sweep
