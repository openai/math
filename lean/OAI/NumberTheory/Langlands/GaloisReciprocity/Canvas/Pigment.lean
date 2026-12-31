module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Mirror
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Zones

/-!
# Paint

Frame paint for a score. Matching via calibrated displacements,
mobility via upstairs rotations. (Winding is separate.)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

open Real
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

open Angular Tiles
variable {S : Song K} {A : Sky}

open _root_.NumberField
open scoped Meridian

/-- Geometry of a system of lifted Frobenius elements. -/
def Pulse [Stabilizers K] (good : Nat.Primes → Prop) (h : Nat.Primes → K) : Prop :=
  ∀ p, good p → ∀ z : TimeGroup K, z.1.toAdd = log p.val → IsConj z.2 (h p) →
  ∃ (x : PlacePt K) (v : FinPlace ℚ), x.rational = v ∧ v.p.val ≠ 5 ∧ z ∈ x.D

namespace Sheet

variable {r : Ribbon A} (P : Sheet K r) (M : Mirror K A)

/-- The book's digits are legible through the pane. -/
def Legible [PeriodRings] (C : Score S) (B : S.M.Book C.d) (T : ℝ) : Prop :=
  ∀ {s} {b : Band}, b.Good → ∀ (i : P.pane s b) (z : TimeGroup K),
    ((P.pix s b).shape i).thick (M.down z) ≠ 0 →
      B.rep.red (digits T) (GalCompact.gal K (P.atPane M s b i).2) =
        B.rep.red (digits T) (GalCompact.gal K z.2)

variable {C : Score S} {m : ℕ} {T : ℝ}
  (hm : Meter C m T) (p : (C.tempo m T).Plan)

def paint : (P.frame M C m T).Paint p where
  ω := C.O.ω
  packet s b i := C.packet (hm.cover p) P.g (P.atPane M s b i)

namespace Sharp

variable {P M} {q : LieQuotient K} (hs : P.Sharp M C q T)

lemma bounded (s : Side) (b : Band) (hb : Stage.FitsBand (C.tempo m T).horizon b)
    (i : P.pane s b) (hs : P.Sharp M C q T) :
    ((P.paint M hm p).packet s b i).Bounded (C.tempo m T).L :=
  C.bounded _ _ _ (fun _ => C.scale_bound _ (hs.time hm hb i))

lemma matching [PeriodRings] [Stabilizers K] (B : S.M.Book C.d)
    (hs : P.Sharp M C q T)
    (hd : C.Damped q (precision T)) (hS : S.Valid)
    {h : Nat.Primes → K} (hr : M.Reflects S h) (hp : Pulse A.good h)
    (hl : P.Legible M C B T) :
    (P.paint M hm p).Matches := by
  intro ℓ hℓ
  have hn := log_nonneg (by exact_mod_cast ℓ.property.one_lt.le : (1 : ℝ) ≤ ℓ.val)
  obtain ⟨a, ha, hmatch⟩ := C.branches hS (hm.cover p) P.g (h ℓ) _ hn hm.length
  refine ⟨a, ha, fun b b' hb hb' i j x y hx hy hj => ?_⟩
  obtain ⟨w, he, ht, hc⟩ := hr.joins C hℓ hj
  let z := M.up x
  let z' := z * C.forward w
  have ez : M.down z = x := M.down_up x
  have ez' : M.down z' = y := by unfold z'; rw [map_mul, ez, he]
  rw [← ez] at hx
  rw [← ez'] at hy
  obtain ⟨tx, mx⟩ := hs.mem hb.toGood (s := C.pos.flip) i z hx
  obtain ⟨ty, my⟩ := hs.mem hb'.toGood (s := C.pos) j z' hy
  have sx := hm.time hb tx
  have sy := hm.time hb' ty
  have hscale : exp (C.d * log ℓ.val) ≤ exp (C.tempo m T).L := by
    refine exp_le_exp.mpr (le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hm.window)
    obtain ⟨ux, vx⟩ := abs_le.mp sx
    obtain ⟨uy, vy⟩ := abs_le.mp sy
    by_cases low : C.pos = .low
    · have : z'.1.toAdd = z.1.toAdd + -w.1.toAdd := by
        rw [show z'=z*w⁻¹ by simp [z', Score.forward, low]]; rfl
      linarith
    · have : z'.1.toAdd = z.1.toAdd + w.1.toAdd := by
        rw [show z'=z*w by simp [z', Score.forward, low]]; rfl
      linarith
  obtain ⟨e, eα, eβ⟩ := hmatch z z' w rfl mx my ht hc hscale (hp ℓ hℓ w ht hc)
  have ix := hs.masked hb.toGood (s := C.pos.flip) i
  have iy := hs.masked hb'.toGood (s := C.pos) j
  have dx := C.β_eq (hm.cover p) _ B ix mx (hl hb.toGood i z hx)
  have dy := C.β_eq (hm.cover p) _ B iy my (hl hb'.toGood j z' hy)
  rw [← dx, ← dy] at eβ
  refine ⟨⟨hs.bounded hm p C.pos.flip _ hb i, hs.bounded hm p C.pos _ hb' j,
    fun l => ⟨_, (ha e l).1, ?_, eβ l⟩⟩, e, eβ⟩
  obtain ⟨N, hN, hN', small⟩ := hm.branch p
  refine match_close ((one_le_exp hm.length).trans hN') (by exact_mod_cast NeZero.pos p.n)
    hN small ((ha e l).1.trans hN') ?_ ?_ (eα l)
  · rw [norm_sub_rev]
    exact hd.packet (hs.near C.pos.flip hb.toGood i z (subset_closure hx)) P.g ix mx
      ((hs.time hm (s := C.pos.flip) hb i).trans hm.small)
      ((hm.rate sx).trans hm.small) l
  · rw [norm_sub_rev]
    exact hd.packet (hs.near C.pos hb'.toGood j z' (subset_closure hy)) P.g iy my
      ((hs.time hm (s := C.pos) hb' j).trans hm.small)
      ((hm.rate sy).trans hm.small) l

end Sharp
end Sheet

/-- Zones grounded upstairs. -/
structure Grounded [Stabilizers K] (q : LieQuotient K) (M : Mirror K A)
    (P : ℝ) (d : Zones A) : Prop where
  thin (t : Set A.Z) (ht : t ∈ d.patch) (x y : TimeGroup K) :
    M.down x ∈ t → M.down y ∈ t → near q (exp (-4*P)) x y
  inf : ∃ (x : PlacePt K) (v : InfinitePlace ℚ), x.rational = v
  walk (r : Setoid A.Z) (hr : r ∈ d.walks) :
    ∃ (x : PlacePt K) (v : InfinitePlace ℚ), x.rational = v ∧
      ∀ z z', r.r z z' → ∃ w ∈ x.D, M.down w = z⁻¹*z'

namespace Sheet.Sharp

lemma mobile [Stabilizers K] {M : Mirror K A} {r : Ribbon A}
    {C : Score S} {P : Sheet K r} {T : ℝ} {m : ℕ} {q : LieQuotient K}
    (hs : P.Sharp M C q T) (hm : Meter C m T) (p : (C.tempo m T).Plan)
    (hd : C.Damped q (precision T)) (hS : Sung S.τ S.M.c S.freq)
    {d : Zones A} (hg : Grounded q M (precision T) d)
    (s : Side) (b : Band) (hb : Stage.FitsBand T b) :
    d.Mobile (P.pix s b) (fun i u =>
      Rotates p.n u ((P.paint M hm p).model s b i) ((P.frame M C m T).v s b i)) := by
  let ε := exp (-precision T)
  have orbit (x : PlacePt K) (v : InfinitePlace ℚ) (hx : x.rational = v)
      (base : TimeGroup K) :
      ∃ u, ∀ i : P.pane s b, ∀ z : TimeGroup K,
        base⁻¹*z ∈ x.D → P.g⁻¹*z.2 ∈ S.H →
        C.Echo P.g (P.atPane M s b i).2 z.2 (ε+ε) →
          Rotates p.n u ((P.paint M hm p).model s b i) ((P.frame M C m T).v s b i) := by
    let ι := {z : TimeGroup K // base⁻¹*z ∈ x.D ∧ P.g⁻¹*z.2 ∈ S.H}
    have h (i j : ι) : i.val⁻¹*j.val ∈ x.D := by
      simpa [mul_assoc] using! x.D.mul_mem (x.D.inv_mem i.property.1) j.property.1
    obtain ⟨U, hU⟩ := hS.chime.rotate C.V C.O x v hx (fun i : ι => i.val) h
      (fun i => hs.mem_D i.property.2) P.g (fun i => i.property.2)
    refine ⟨fun y => (U (WithLp.toLp _ y)).ofLp, fun i z hz hm' he => ?_⟩
    erw [Sheet.frame_v]
    refine he.rotates (hm.cover p) _ U ?_ ?_
    · unfold Song.phase
      rw [show S.path P.g z.2 = ⟨_, hm'⟩ from Subtype.ext (S.path_val hm')]
      exact hU ⟨z, hz, hm'⟩
    · exact (mul_le_mul_of_nonneg_right (C.scale_bound s
        (hs.time hm (hm.fits hb) i)) (by unfold ε; positivity)).trans (hm.move p)
  constructor
  · intro t ht
    by_cases h : ∃ z : TimeGroup K, M.down z ∈ t ∧ P.g⁻¹*z.2 ∈ S.H
    · obtain ⟨x, v, hx⟩ := hg.inf
      obtain ⟨z, hz, hz'⟩ := h
      obtain ⟨u, hu⟩ := orbit x v hx z
      refine ⟨u, fun i y hy hi => hu i z (by simp) hz' ?_⟩
      rw [← M.down_up y] at hy hi
      have my := (hs.mem hb.toGood i _ hi).2
      exact (hd.echo (hs.near s hb.toGood i _ (subset_closure hi)) _
        (hs.masked hb.toGood i) my).trans
          (hd.echo (hg.thin _ ht _ _ hy hz) _ my hz')
    · refine ⟨id, fun i y hy hi => False.elim (h ⟨M.up y, ?_⟩)⟩
      rw [← M.down_up y] at hy hi
      exact ⟨hy, (hs.mem hb.toGood i _ hi).2⟩
  · intro r hr y
    obtain ⟨x, v, hx, h⟩ := hg.walk r hr
    obtain ⟨u, hu⟩ := orbit x v hx (M.up y)
    refine ⟨u, fun i y' hy hi => ?_⟩
    obtain ⟨w, hw, e⟩ := h _ _ hy
    have he : M.down (M.up y*w) = y' := by rw [map_mul, M.down_up, e, mul_inv_cancel_left]
    rw [← he] at hi
    have ha := hs.closed hb.toGood i _ hi
    refine hu i _ (by simpa) ha ?_
    exact (hd.echo (hs.near s hb.toGood i _ hi) _ (hs.masked hb.toGood i) ha).mono
      (le_add_of_nonneg_right (exp_pos _).le)

end Sheet.Sharp
end OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas
